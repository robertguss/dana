import DanaCore.ConfDispatch

namespace DanaCore

def directParents (p : Program) (i : Nat) : List Nat :=
  match p.plans[i]? with
  | none => []
  | some q =>
    match q.op with
    | .read _ _ => []
    | .join _ a b _ | .union a b => [a, b]
    | .groups j .. | .cells j .. =>
      match p.plans[j]? with
      | some qj =>
        match qj.op with
        | .summarize base .. => [j, base]
        | _ => [j]
      | none => [j]
    | .select j _ | .drop j _ | .rename j _ | .limit j _ | .where j _
    | .derive j _ | .sort j _ | .distinct j | .dedupe j _ | .window j ..
    | .wider j .. | .longer j .. | .summarize j .. | .redact j _
    | .shuffle j | .declassify j .. | .pseudonymize j .. => [j]

inductive PlanAncestor (p : Program) : Nat → Nat → Prop where
  | refl (i : Nat) : PlanAncestor p i i
  | step {a b c : Nat} : b ∈ directParents p c → PlanAncestor p a b → PlanAncestor p a c

theorem PlanAncestor.of_parent {p : Program} {a b : Nat} (h : a ∈ directParents p b) :
    PlanAncestor p a b := .step h (.refl a)

theorem PlanAncestor.trans {p : Program} {a b c : Nat}
    (h1 : PlanAncestor p a b) (h2 : PlanAncestor p b c) : PlanAncestor p a c := by
  induction h2 with
  | refl => exact h1
  | step hpar _ ih => exact .step hpar ih

def isNewlyVisibleRelease (L : TagSet) (p : Program) (ctx : Context) (r : Nat) : Prop :=
  ∃ q before, p.plans[r]? = some q ∧ baselineReleaseType p r q.op ctx = some before ∧
    newlyVisible L before q.ty = true

def isReleaseAncestor (L : TagSet) (p : Program) (ctx : Context) (m : Nat) : Prop :=
  ∃ r, isNewlyVisibleRelease L p ctx r ∧ PlanAncestor p m r

def noShuffleInReleaseAncestors (L : TagSet) (p : Program) (ctx : Context) : Prop :=
  ∀ (i j : Nat) (q prev : Plan),
    isReleaseAncestor L p ctx i →
    p.plans[i]? = some q → q.op = .shuffle j → p.plans[j]? = some prev →
    q.ty.membership.within L = true → q.ty.order.within L = true →
    prev.ty.order.within L = true

theorem runPlans_bags_prefix (r : Request) (inputs : Array (Rows × Rows))
    (plans : List Plan) (bags : Array Rows) (l : Label) (k : Nat) (row : Rows)
    (h : bags[k]? = some row) :
    (runPlans r inputs plans bags l).bags[k]? = some row := by
  induction plans generalizing bags l with
  | nil => exact h
  | cons q qs ih =>
    unfold runPlans
    split
    · exact h
    · apply ih
      have hlt : k < bags.size := (Array.getElem?_eq_some_iff.mp h).1
      rw [Array.getElem?_push,ite_eq_right_iff.mpr (fun heq => by omega)]; exact h

theorem runPlans_step_eq (r : Request) (inputs : Array (Rows × Rows))
    (k : Nat) (qs : List Plan) (bags : Array Rows) (l : Label)
    (hsize : bags.size = k) (hqs : ∀ m, qs[m]? = r.program.plans[k + m]?)
    (i : Nat) (q : Plan) (row : Rows)
    (hi : k ≤ i) (hq : r.program.plans[i]? = some q)
    (hbag : (runPlans r inputs qs bags l).bags[i]? = some row) :
    ∃ pre : Array Rows, pre.size = i ∧
      (∀ m, m < i → pre[m]? = (runPlans r inputs qs bags l).bags[m]?) ∧
      evalPlan r.program i q inputs pre r.live.permutations r.live.macs = .ok row := by
  induction qs generalizing k bags l with
  | nil =>
    simp only [runPlans] at hbag
    have hlt := (Array.getElem?_eq_some_iff.mp hbag).1
    omega
  | cons q0 rest ih =>
    have hq0 : r.program.plans[k]? = some q0 := by simpa using (hqs 0).symm
    unfold runPlans at hbag
    rw [hsize] at hbag
    cases hev : evalPlan r.program k q0 inputs bags r.live.permutations r.live.macs with
    | error e =>
      rw [hev] at hbag; dsimp only at hbag
      have hlt := (Array.getElem?_eq_some_iff.mp hbag).1
      omega
    | ok rows0 =>
      have hstep_run : runPlans r inputs (q0 :: rest) bags l =
          runPlans r inputs rest (bags.push rows0) (l.join q0.ty.outcome) := by
        conv => lhs; unfold runPlans
        rw [hsize,hev]
      rw [hev] at hbag; dsimp only at hbag
      by_cases hki : k = i
      · subst hki
        rw [hq0] at hq; injection hq with heq; subst heq
        have hget : (runPlans r inputs rest (bags.push rows0) (l.join q0.ty.outcome)).bags[k]? = some rows0 :=
          runPlans_bags_prefix r inputs rest (bags.push rows0) _ k rows0 (by rw [← hsize,Array.getElem?_push_size])
        rw [hget] at hbag; injection hbag with hr; subst hr
        refine ⟨bags,hsize,?_,hev⟩
        intro m hm
        have hlt : m < bags.size := by omega
        have hbm : (bags.push rows0)[m]? = bags[m]? := by
          rw [Array.getElem?_push,ite_eq_right_iff.mpr (fun heq => by omega)]
        cases hbm' : bags[m]? with
        | none => have := Array.getElem?_eq_none_iff.mp hbm'; omega
        | some v =>
          rw [hstep_run]
          exact (runPlans_bags_prefix r inputs rest (bags.push rows0) _ m v (by rw [hbm,hbm'])).symm
      · have hqs' : ∀ m, rest[m]? = r.program.plans[k + 1 + m]? := fun m => by
          rw [show k + 1 + m = k + (m + 1) by omega]; exact hqs (m + 1)
        rw [hstep_run]
        exact ih (k + 1) (bags.push rows0) (l.join q0.ty.outcome) (by simp [hsize]) hqs' (by omega) hbag

private theorem evalPlan_eq_of_parents {p : Program} {i : Nat} {q : Plan}
    {inputs : Array (Rows × Rows)} {bags₁ bags₂ : Array Rows}
    {perms₁ perms₂ : List Permutation} {macs₁ macs₂ : List MacEntry}
    (hq : p.plans[i]? = some q)
    (hpar : ∀ j ∈ directParents p i, bags₁[j]? = bags₂[j]?)
    (hmacs : macs₁ = macs₂)
    (hperm : ∀ n,
      perms₁.filter (fun (k, sz, _) => k == i && sz == n) =
      perms₂.filter (fun (k, sz, _) => k == i && sz == n)) :
    evalPlan p i q inputs bags₁ perms₁ macs₁ = evalPlan p i q inputs bags₂ perms₂ macs₂ := by
  subst hmacs
  unfold evalPlan
  cases hop : q.op with
  | read _ _ => rfl
  | join _ a b _ | union a b =>
    have ha : bags₁[a]? = bags₂[a]? := hpar a (by simp [directParents, hq, hop])
    have hb : bags₁[b]? = bags₂[b]? := hpar b (by simp [directParents, hq, hop])
    simp only [ha, hb]
  | groups j k n mode | cells j k n cols =>
    dsimp only
    unfold suppress
    cases hpj : p.plans[j]? with
    | none => dsimp only
    | some qj =>
      dsimp only
      cases hsum : qj.op with
      | summarize base ns aggs =>
        have hj : bags₁[j]? = bags₂[j]? := hpar j (by simp [directParents, hq, hop, hpj, hsum])
        have hb : bags₁[base]? = bags₂[base]? := hpar base (by simp [directParents, hq, hop, hpj, hsum])
        dsimp only
        rw [hj, hb]
      | _ => dsimp only
  | shuffle j =>
    have hj : bags₁[j]? = bags₂[j]? := hpar j (by simp [directParents, hq, hop])
    dsimp only
    rw [hj]
    cases bags₂[j]? with
    | none => rfl
    | some xs =>
      dsimp only [bind, Except.bind, shuffleRows]
      rw [hperm xs.length]
  | select j _ | drop j _ | rename j _ | limit j _ | «where» j _
  | derive j _ | sort j _ | distinct j | dedupe j _ | window j _ _ _
  | wider j _ _ _ | longer j _ _ _ | summarize j _ _ | redact j _
  | declassify j _ _ | pseudonymize j _ _ _ =>
    have hj : bags₁[j]? = bags₂[j]? := hpar j (by simp [directParents, hq, hop])
    simp only [hj]

theorem bag_independent_of_non_ancestor_perms {p : Program} {ctx : Context}
    {tests : List Environment} {env₁ env₂ : Environment} {inputs : Array (Rows × Rows)}
    {l : Label} {target : Nat} {row₁ row₂ : Rows}
    (hmacs : env₁.macs = env₂.macs)
    (hperms : ∀ m n, PlanAncestor p m target →
      env₁.permutations.filter (fun (k, sz, _) => k == m && sz == n) =
      env₂.permutations.filter (fun (k, sz, _) => k == m && sz == n))
    (h1 : (runPlans ⟨p,ctx,env₁,tests⟩ inputs p.plans #[] l).bags[target]? = some row₁)
    (h2 : (runPlans ⟨p,ctx,env₂,tests⟩ inputs p.plans #[] l).bags[target]? = some row₂) :
    row₁ = row₂ := by
  let rA : Request := ⟨p,ctx,env₁,tests⟩
  let rB : Request := ⟨p,ctx,env₂,tests⟩
  let bagsA := (runPlans rA inputs p.plans #[] l).bags
  let bagsB := (runPlans rB inputs p.plans #[] l).bags
  have hlt_len : ∀ (r : Request) (ps : List Plan) (bs : Array Rows) (lb : Label),
      (runPlans r inputs ps bs lb).bags.size ≤ bs.size + ps.length := by
    intro r ps
    induction ps with
    | nil => intro bs lb; simp [runPlans]
    | cons q qs ih =>
      intro bs lb
      unfold runPlans
      split
      · simp
      · rename_i rows _
        have := ih (bs.push rows) (lb.join q.ty.outcome)
        simp at this ⊢; omega
  have hstrong : ∀ N m, m < N → PlanAncestor p m target →
      ∀ v₁ v₂, bagsA[m]? = some v₁ → bagsB[m]? = some v₂ → v₁ = v₂ := by
    intro N
    induction N with
    | zero => intro m hm; omega
    | succ N ih =>
      intro m hm hanc v₁ v₂ hb₁ hb₂
      by_cases hlt : m < N
      · exact ih m hlt hanc v₁ v₂ hb₁ hb₂
      · have heq : m = N := by omega
        subst heq
        have hms1 : m < bagsA.size := (Array.getElem?_eq_some_iff.mp hb₁).1
        have hms2 : m < bagsB.size := (Array.getElem?_eq_some_iff.mp hb₂).1
        have hmp : m < p.plans.length := by
          have := hlt_len rA p.plans #[] l
          dsimp only [bagsA] at hms1
          simp at this; omega
        obtain ⟨q, hq⟩ : ∃ q, p.plans[m]? = some q := ⟨p.plans[m]'hmp, List.getElem?_eq_getElem hmp⟩
        obtain ⟨pre₁, hsz₁, hpre₁, hev₁⟩ := runPlans_step_eq rA inputs 0 p.plans #[] l rfl
          (fun k => by simp [rA]) m q v₁ (Nat.zero_le m) (by simpa [rA] using hq) hb₁
        obtain ⟨pre₂, hsz₂, hpre₂, hev₂⟩ := runPlans_step_eq rB inputs 0 p.plans #[] l rfl
          (fun k => by simp [rB]) m q v₂ (Nat.zero_le m) (by simpa [rB] using hq) hb₂
        have hpar : ∀ j ∈ directParents p m, pre₁[j]? = pre₂[j]? := by
          intro j hj
          by_cases hjm : j < m
          · rw [hpre₁ j hjm, hpre₂ j hjm]
            have hj1 : j < bagsA.size := by omega
            have hj2 : j < bagsB.size := by omega
            have hv1 : bagsA[j]? = some (bagsA[j]'hj1) := Array.getElem?_eq_getElem hj1
            have hv2 : bagsB[j]? = some (bagsB[j]'hj2) := Array.getElem?_eq_getElem hj2
            rw [hv1, hv2, ih j hjm (PlanAncestor.trans (.of_parent hj) hanc) _ _ hv1 hv2]
          · have hn1 : pre₁[j]? = none := Array.getElem?_eq_none (by omega)
            have hn2 : pre₂[j]? = none := Array.getElem?_eq_none (by omega)
            rw [hn1, hn2]
        have heq_ev := evalPlan_eq_of_parents (inputs := inputs) hq hpar hmacs (fun n => hperms m n hanc)
        rw [hev₁, hev₂] at heq_ev
        exact Except.ok.inj heq_ev
  exact hstrong (target + 1) target (Nat.lt_succ_self target) (.refl target) row₁ row₂ h1 h2

end DanaCore
