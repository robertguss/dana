import DanaCore.IntegrityControl
import DanaCore.SinkSafety
import DanaCore.Soundness

namespace DanaCore

def planValTraces (p : Program) (bags : Array Rows) : List PlanValTrace :=
  p.plans.map fun q => planValTrace p q bags

def executionPlanTraces (r : Request) (sources : List SourceResult) : List PlanValTrace :=
  planValTraces r.program (evaluatedPrefix r sources).bags

def interpretingIntents (p : Program) (r : Result) : List Intent :=
  (emitted r).filter fun x => (p.sinks[x.sink]?.map interpretsCells).getD false

def resultCode : Result → Option Code
  | .error c _ => some c
  | .ok .. => none

def interpretingIntentsAgree (p : Program) (xs ys : List Intent) : Prop :=
  xs.length = ys.length ∧
  ∀ k (h1 : k < xs.length) (h2 : k < ys.length),
    (xs[k]'h1).sink = (ys[k]'h2).sink ∧
    ∀ s, p.sinks[(xs[k]'h1).sink]? = some s →
      (xs[k]'h1).rows.map (projRow trustLevel s.ty.input.fields) =
        (ys[k]'h2).rows.map (projRow trustLevel s.ty.input.fields) ∧
      (xs[k]'h1).rows.map (textCells s.ty.input.fields) =
        (ys[k]'h2).rows.map (textCells s.ty.input.fields) ∧
      ((∀ f ∈ s.ty.input.fields, f.label.trust = .trusted) → (xs[k]'h1).rows = (ys[k]'h2).rows)

private theorem gather_len_label {ss : List Source} {xs : List SourceResult} {l o : Label}
    {ins : List (Rows × Rows)} (h : gather ss xs l = .ok (ins,o)) :
    ins.length = ss.length ∧ o = ss.foldl (fun acc s => acc.join s.ty.accepted.outcome) l := by
  induction ss generalizing xs l ins with
  | nil => cases xs <;> simp [gather] at h; cases h.1; cases h.2; exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    cases xs with
    | nil => simp [gather] at h
    | cons x xs =>
      unfold gather at h
      cases hx : x.2 with
      | error _ => simp [hx,throw,throwThe,MonadExceptOf.throw] at h
      | ok rows =>
        simp only [hx] at h
        cases hg : gather ss xs (l.join s.ty.accepted.outcome) with
        | error _ => simp [hg,bind,Except.bind] at h
        | ok res =>
          simp only [hg,bind,Except.bind,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨hl,ho⟩ := ih hg
          exact ⟨by simp [hl],ho⟩

private theorem stage_label_eq {bags : Array Rows} {idx : Nat} {ss : List Sink} {l d : Label}
    {is : List Intent} (h : stage bags idx ss l = .ok (is,d)) :
    d = ss.foldl (fun acc s => match s.ty.destination with | .dbUpsert .. => acc.join s.ty.input.all | _ => acc) l := by
  induction ss generalizing idx l is with
  | nil => simp [stage] at h; exact h.2.symm
  | cons s ss ih =>
    unfold stage at h
    cases hb : bags[s.plan]? with
    | none => simp [hb] at h
    | some rows =>
      simp only [hb] at h
      cases hm : makeIntent idx s rows with
      | error _ => rw [hm] at h; cases h
      | ok x =>
        rw [hm] at h; dsimp only at h
        split at h
        · cases h
        · rename_i ys d' rest; cases h; exact ih rest

private theorem runPlans_prefix_agree (r : Request) (inputs : Array (Rows × Rows))
    (qs : List Plan) (bags : Array Rows) (l : Label) :
    ∀ k < bags.size, (runPlans r inputs qs bags l).bags[k]? = bags[k]? := by
  induction qs generalizing bags l with
  | nil => intro k _; rfl
  | cons q rest ih =>
    intro k hk
    unfold runPlans
    cases evalPlan r.program bags.size q inputs bags r.live.permutations r.live.macs with
    | error _ => rfl
    | ok rows =>
      have hk' : k < (bags.push rows).size := by rw [Array.size_push]; omega
      rw [ih (bags.push rows) (l.join q.ty.outcome) k hk',Array.getElem?_push_lt hk,Array.getElem?_eq_getElem hk]

private theorem runPlans_step_eq_int (r : Request) (inputs : Array (Rows × Rows)) (start : Nat)
    (qs : List Plan) (bags : Array Rows) (l : Label) (hsz : bags.size = start)
    (hmatch : ∀ m, qs[m]? = r.program.plans[start + m]?) :
    ∀ i q row, start ≤ i → r.program.plans[i]? = some q →
      (runPlans r inputs qs bags l).bags[i]? = some row →
      ∃ pre, pre.size = i ∧
        (∀ j < i, pre[j]? = (runPlans r inputs qs bags l).bags[j]?) ∧
        evalPlan r.program i q inputs pre r.live.permutations r.live.macs = .ok row := by
  induction qs generalizing start bags l with
  | nil =>
    intro i _ row hle _ hb
    unfold runPlans at hb; dsimp only at hb
    have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    omega
  | cons hd tl ih =>
    intro i q row hle hq hb
    unfold runPlans at hb
    cases hev : evalPlan r.program bags.size hd inputs bags r.live.permutations r.live.macs with
    | error _ =>
      rw [hev] at hb; dsimp only at hb
      have hlt := (Array.getElem?_eq_some_iff.mp hb).1
      omega
    | ok rows =>
      rw [hev] at hb
      by_cases heq : i = start
      · subst heq
        have hhd : hd = q := by
          have h0 := hmatch 0; simp only [List.getElem?_cons_zero,Nat.add_zero] at h0
          rw [hq] at h0; exact Option.some.inj h0
        subst hhd
        have hrows : rows = row := by
          have hlt : bags.size < (bags.push rows).size := by rw [Array.size_push]; omega
          have h1 := runPlans_prefix_agree r inputs tl (bags.push rows) (l.join hd.ty.outcome) bags.size hlt
          rw [hsz] at h1; rw [h1,← hsz,Array.getElem?_push_size] at hb
          exact Option.some.inj hb
        subst hrows
        refine ⟨bags,hsz,fun j hj => ?_,by rwa [← hsz]⟩
        have h1 := runPlans_prefix_agree r inputs tl (bags.push rows) (l.join hd.ty.outcome) j (by rw [Array.size_push]; omega)
        unfold runPlans; rw [hev]; dsimp only
        rw [h1,Array.getElem?_push_lt (by omega),Array.getElem?_eq_getElem (by omega)]
      · have hlt_i : start + 1 ≤ i := by omega
        obtain ⟨pre,hps,hpa,hpe⟩ := ih (start + 1) (bags.push rows) (l.join hd.ty.outcome)
          (by rw [Array.size_push,hsz])
          (fun m => by
            have := hmatch (m + 1)
            simpa [List.getElem?_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using this)
          i q row hlt_i hq hb
        refine ⟨pre,hps,fun j hj => ?_,hpe⟩
        unfold runPlans; rw [hev]; exact hpa j hj

private theorem planValTrace_prefix {p : Program} {ctx : Context} {i : Nat} {q : Plan}
    {pre full : Array Rows}
    (hchk : check p (some ctx) = .ok ()) (hq : p.plans[i]? = some q)
    (hpre : ∀ j < i, pre[j]? = full[j]?) :
    planValTrace p q pre = planValTrace p q full := by
  have hinf : inferPlan p i q.op (some ctx) = .ok q.ty :=
    (graph_checked hchk).2 (q,i) (List.mem_zipIdx_iff_getElem?.mpr hq)
  obtain ⟨_,hraw,_,_,_,_,_⟩ := inferPlan_raw_fields hinf
  unfold planValTrace
  cases hop : q.op with
  | «where» j _ | derive j _ | summarize j _ _ | window j _ _ _ =>
    rw [hop] at hraw; unfold inferRaw at hraw
    obtain ⟨_,ht,_⟩ := ok_bind hraw
    obtain ⟨hj,_,_,_⟩ := priorTy_some ht
    simp only [opExprParent,hpre j hj]
  | _ => simp [opExprParent]

private theorem checked_sources_idx {p : Program} {ctx : Context}
    (hchk : check p (some ctx) = .ok ()) :
    ∀ j s, p.sources[j]? = some s → checkSource p (0 + j) s (some ctx) = .ok () := by
  intro j s hs
  simpa using (graph_checked hchk).1 (s,j) (List.mem_zipIdx_iff_getElem?.mpr hs)

theorem prefix_trust {p : Program} {ctx : Context} {tests : List Environment}
    {a b : Environment} {x y : List SourceResult}
    (hchk : check p (some ctx) = .ok ())
    (hprep₁ : prepareSources p ctx a = some x) (hprep₂ : prepareSources p ctx b = some y)
    (htrusted : trustedInputs p.sources a.inputs b.inputs)
    (hperms : a.permutations = b.permutations) (hmacs : a.macs = b.macs)
    (hpt : executionPlanTraces ⟨p,ctx,a,tests⟩ x = executionPlanTraces ⟨p,ctx,b,tests⟩ y) :
    ∀ (i : Nat) (q : Plan) (row₁ row₂ : Rows), p.plans[i]? = some q →
      (evaluatedPrefix ⟨p,ctx,a,tests⟩ x).bags[i]? = some row₁ →
      (evaluatedPrefix ⟨p,ctx,b,tests⟩ y).bags[i]? = some row₂ →
      projTable trustLevel q.ty row₁ row₂ := by
  let r₁ : Request := ⟨p,ctx,a,tests⟩
  let r₂ : Request := ⟨p,ctx,b,tests⟩
  have htyp₁ : typedBags p (evaluatedPrefix r₁ x).bags := live_prefix_schema r₁ x hchk hprep₁
  have htyp₂ : typedBags p (evaluatedPrefix r₂ y).bags := live_prefix_schema r₂ y hchk hprep₂
  cases hg₁ : gather p.sources x bottom with
  | error e =>
    intro i _ _ _ _ hb₁; unfold evaluatedPrefix at hb₁; rw [hg₁] at hb₁; simp at hb₁
  | ok p₁ =>
    cases hg₂ : gather p.sources y bottom with
    | error e =>
      intro i _ _ _ _ _ hb₂; unfold evaluatedPrefix at hb₂; rw [hg₂] at hb₂; simp at hb₂
    | ok p₂ =>
      rcases p₁ with ⟨ins₁,o₁⟩; rcases p₂ with ⟨ins₂,o₂⟩
      have hins : ∀ (j : Nat) (s : Source) (q₁ q₂ : Rows × Rows), p.sources[j]? = some s →
          ins₁.toArray[j]? = some q₁ → ins₂.toArray[j]? = some q₂ →
          projTable trustLevel s.ty.accepted q₁.1 q₂.1 ∧
          (∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy q₁.2 q₂.2) := by
        intro j s q₁ q₂ hs hq₁ hq₂
        have hg := gather_trust (checked_sources_idx hchk) htrusted hprep₁ hprep₂ hg₁ hg₂
        exact hg j s q₁ q₂ hs (by simpa using hq₁) (by simpa using hq₂)
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro q row₁ row₂ hq hb₁ hb₂
        have hb₁' : (runPlans r₁ ins₁.toArray p.plans #[] o₁).bags[i]? = some row₁ := by
          unfold evaluatedPrefix at hb₁; rw [hg₁] at hb₁; exact hb₁
        have hb₂' : (runPlans r₂ ins₂.toArray p.plans #[] o₂).bags[i]? = some row₂ := by
          unfold evaluatedPrefix at hb₂; rw [hg₂] at hb₂; exact hb₂
        obtain ⟨pre₁,hsz₁,hpre₁,hev₁⟩ := runPlans_step_eq_int r₁ ins₁.toArray 0 p.plans #[] o₁ rfl
          (fun m => by simp [r₁]) i q row₁ (Nat.zero_le i) (by simpa [r₁] using hq) hb₁'
        obtain ⟨pre₂,hsz₂,hpre₂,hev₂⟩ := runPlans_step_eq_int r₂ ins₂.toArray 0 p.plans #[] o₂ rfl
          (fun m => by simp [r₂]) i q row₂ (Nat.zero_le i) (by simpa [r₂] using hq) hb₂'
        have hpre_eq₁ : ∀ j < i, pre₁[j]? = (evaluatedPrefix r₁ x).bags[j]? := fun j hj => by
          unfold evaluatedPrefix; rw [hg₁]; exact hpre₁ j hj
        have hpre_eq₂ : ∀ j < i, pre₂[j]? = (evaluatedPrefix r₂ y).bags[j]? := fun j hj => by
          unfold evaluatedPrefix; rw [hg₂]; exact hpre₂ j hj
        have htpre₁ : typedBags p pre₁ := fun j r hj => by
          have hjlt : j < i := by have := (Array.getElem?_eq_some_iff.mp hj).1; omega
          exact htyp₁ j r (hpre_eq₁ j hjlt ▸ hj)
        have htpre₂ : typedBags p pre₂ := fun j r hj => by
          have hjlt : j < i := by have := (Array.getElem?_eq_some_iff.mp hj).1; omega
          exact htyp₂ j r (hpre_eq₂ j hjlt ▸ hj)
        have hprev : ∀ (j : Nat) (prev : Plan) (r1 r2 : Rows), j < i → p.plans[j]? = some prev →
            pre₁[j]? = some r1 → pre₂[j]? = some r2 → projTable trustLevel prev.ty r1 r2 :=
          fun j prev r1 r2 hj hpj hp1 hp2 => ih j hj prev r1 r2 hpj (hpre_eq₁ j hj ▸ hp1) (hpre_eq₂ j hj ▸ hp2)
        have hvt : planValTrace p q pre₁ = planValTrace p q pre₂ := by
          rw [planValTrace_prefix hchk hq hpre_eq₁,planValTrace_prefix hchk hq hpre_eq₂]
          have hget := congrArg (·[i]?) hpt
          simp only [executionPlanTraces,planValTraces,List.getElem?_map,hq,Option.map_some] at hget
          exact Option.some.inj hget
        exact evalPlan_trust_step hchk hq htpre₁ htpre₂ hins hprev hperms hmacs hvt hev₁ hev₂

private theorem runPlans_control_eq {p : Program} {ctx : Context} {tests : List Environment}
    {a b : Environment} {x y : List SourceResult}
    {ins₁ ins₂ : List (Rows × Rows)} {o : Label}
    (hchk : check p (some ctx) = .ok ())
    (hct_plans : p.plans.all (planControlTrusted p) = true)
    (hprep₁ : prepareSources p ctx a = some x) (hprep₂ : prepareSources p ctx b = some y)
    (hg₁ : gather p.sources x bottom = .ok (ins₁,o))
    (hg₂ : gather p.sources y bottom = .ok (ins₂,o))
    (hsz₁ : ins₁.length = p.sources.length) (hsz₂ : ins₂.length = p.sources.length)
    (hins : ∀ (j : Nat) (s : Source) (q₁ q₂ : Rows × Rows), p.sources[j]? = some s →
      ins₁[j]? = some q₁ → ins₂[j]? = some q₂ →
      projTable trustLevel s.ty.accepted q₁.1 q₂.1 ∧
      (∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy q₁.2 q₂.2))
    (hperms : a.permutations = b.permutations) (hmacs : a.macs = b.macs)
    (hpt : executionPlanTraces ⟨p,ctx,a,tests⟩ x = executionPlanTraces ⟨p,ctx,b,tests⟩ y) :
    let pre₁ := evaluatedPrefix ⟨p,ctx,a,tests⟩ x
    let pre₂ := evaluatedPrefix ⟨p,ctx,b,tests⟩ y
    (∃ e l, pre₁.status = .error (e,l) ∧ pre₂.status = .error (e,l)) ∨
    (∃ l, pre₁.status = .ok l ∧ pre₂.status = .ok l ∧
      pre₁.bags.size = p.plans.length ∧ pre₂.bags.size = p.plans.length ∧
      ∀ (i : Nat) (q : Plan) (r₁ r₂ : Rows), p.plans[i]? = some q →
        pre₁.bags[i]? = some r₁ → pre₂.bags[i]? = some r₂ →
        projTable trustLevel q.ty r₁ r₂) := by
  let r₁ : Request := ⟨p,ctx,a,tests⟩
  let r₂ : Request := ⟨p,ctx,b,tests⟩
  have htyp₁ : typedBags p (evaluatedPrefix r₁ x).bags := live_prefix_schema r₁ x hchk hprep₁
  have htyp₂ : typedBags p (evaluatedPrefix r₂ y).bags := live_prefix_schema r₂ y hchk hprep₂
  have hinsA : ∀ (j : Nat) (s : Source) (q₁ q₂ : Rows × Rows), p.sources[j]? = some s →
      ins₁.toArray[j]? = some q₁ → ins₂.toArray[j]? = some q₂ →
      projTable trustLevel s.ty.accepted q₁.1 q₂.1 ∧
      (∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy q₁.2 q₂.2) :=
    fun j s q₁ q₂ hs h1 h2 => hins j s q₁ q₂ hs (by simpa using h1) (by simpa using h2)
  have step : ∀ (qs : List Plan) (bags₁ bags₂ : Array Rows) (l : Label),
      bags₁.size = bags₂.size →
      (∀ m, qs[m]? = p.plans[bags₁.size + m]?) →
      bags₁.size + qs.length = p.plans.length →
      (runPlans r₁ ins₁.toArray qs bags₁ l).bags = (evaluatedPrefix r₁ x).bags →
      (runPlans r₂ ins₂.toArray qs bags₂ l).bags = (evaluatedPrefix r₂ y).bags →
      summarizedOk p bags₁ → summarizedOk p bags₂ →
      (∀ (j : Nat) (prev : Plan) (u v : Rows), j < bags₁.size → p.plans[j]? = some prev →
        bags₁[j]? = some u → bags₂[j]? = some v → projTable trustLevel prev.ty u v) →
      (∃ e l', (runPlans r₁ ins₁.toArray qs bags₁ l).status = .error (e,l') ∧
        (runPlans r₂ ins₂.toArray qs bags₂ l).status = .error (e,l')) ∨
      (∃ l', (runPlans r₁ ins₁.toArray qs bags₁ l).status = .ok l' ∧
        (runPlans r₂ ins₂.toArray qs bags₂ l).status = .ok l' ∧
        (runPlans r₁ ins₁.toArray qs bags₁ l).bags.size = p.plans.length ∧
        (runPlans r₂ ins₂.toArray qs bags₂ l).bags.size = p.plans.length ∧
        ∀ (i : Nat) (q : Plan) (u v : Rows), p.plans[i]? = some q →
          (runPlans r₁ ins₁.toArray qs bags₁ l).bags[i]? = some u →
          (runPlans r₂ ins₂.toArray qs bags₂ l).bags[i]? = some v →
          projTable trustLevel q.ty u v) := by
    intro qs
    induction qs with
    | nil =>
      intro bags₁ bags₂ l hbe _ hlen _ _ _ _ hprev
      unfold runPlans
      refine Or.inr ⟨l,rfl,rfl,by simpa using hlen,by simpa [hbe] using hlen,?_⟩
      intro i q u v hq hu hv
      have hi : i < bags₁.size := (Array.getElem?_eq_some_iff.mp hu).1
      exact hprev i q u v hi hq hu hv
    | cons q rest ih =>
      intro bags₁ bags₂ l hbe hm hlen hfull₁ hfull₂ hsok₁ hsok₂ hprev
      have hq : p.plans[bags₁.size]? = some q := by
        have := hm 0; simpa using this.symm
      have hct : planControlTrusted p q = true := List.all_eq_true.mp hct_plans q (List.mem_of_getElem? hq)
      have hp₁ : ∀ j < bags₁.size, bags₁[j]? = (evaluatedPrefix r₁ x).bags[j]? := fun j hj => by
        rw [← hfull₁]; exact (runPlans_prefix_agree r₁ ins₁.toArray (q::rest) bags₁ l j hj).symm
      have hp₂ : ∀ j < bags₂.size, bags₂[j]? = (evaluatedPrefix r₂ y).bags[j]? := fun j hj => by
        rw [← hfull₂]; exact (runPlans_prefix_agree r₂ ins₂.toArray (q::rest) bags₂ l j hj).symm
      have ht₁ : typedBags p bags₁ := fun j u hu => by
        have hj : j < bags₁.size := (Array.getElem?_eq_some_iff.mp hu).1
        exact htyp₁ j u (hp₁ j hj ▸ hu)
      have ht₂ : typedBags p bags₂ := fun j v hv => by
        have hj : j < bags₂.size := (Array.getElem?_eq_some_iff.mp hv).1
        exact htyp₂ j v (hp₂ j hj ▸ hv)
      have hvt : planValTrace p q bags₁ = planValTrace p q bags₂ := by
        have hp₂' : ∀ j < bags₁.size, bags₂[j]? = (evaluatedPrefix r₂ y).bags[j]? := fun j hj => hp₂ j (by omega)
        rw [planValTrace_prefix hchk hq hp₁,planValTrace_prefix hchk hq hp₂']
        have hget := congrArg (·[bags₁.size]?) hpt
        simp only [executionPlanTraces,planValTraces,List.getElem?_map,hq,Option.map_some] at hget
        exact Option.some.inj hget
      have hstep := evalPlan_control_step hchk hq hct ht₁ ht₂ hsok₁ hsok₂
        (by simpa using hsz₁) (by simpa using hsz₂) rfl hbe.symm hinsA hprev hperms hmacs hvt
      rcases hstep with ⟨e,he₁,he₂⟩|⟨out₁,out₂,ho₁,ho₂,hpt_q⟩
      · have he₂' : evalPlan p bags₂.size q ins₂.toArray bags₂ b.permutations b.macs = .error e := hbe ▸ he₂
        refine Or.inl ⟨e,l.join q.ty.outcome,?_,?_⟩
        · unfold runPlans; simp only [r₁,he₁]
        · unfold runPlans; simp only [r₂,he₂']
      · have ho₂' : evalPlan p bags₂.size q ins₂.toArray bags₂ b.permutations b.macs = .ok out₂ := hbe ▸ ho₂
        unfold runPlans
        simp only [r₁,r₂,ho₁,ho₂']
        have hf₁' : (runPlans r₁ ins₁.toArray rest (bags₁.push out₁) (l.join q.ty.outcome)).bags = (evaluatedPrefix r₁ x).bags := by
          rw [← hfull₁]; conv => rhs; unfold runPlans; simp only [r₁,ho₁]
        have hf₂' : (runPlans r₂ ins₂.toArray rest (bags₂.push out₂) (l.join q.ty.outcome)).bags = (evaluatedPrefix r₂ y).bags := by
          rw [← hfull₂]; conv => rhs; unfold runPlans; simp only [r₂,ho₂']
        exact ih (bags₁.push out₁) (bags₂.push out₂) (l.join q.ty.outcome) (by simp [hbe])
          (fun m => by simpa [Array.size_push,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hm (m + 1))
          (by simp [Array.size_push] at *; omega)
          hf₁' hf₂'
          (summarizedOk_push hchk hq hsok₁ ho₁)
          (summarizedOk_push hchk (hbe ▸ hq) hsok₂ ho₂')
          (fun j prev u v hj hpj hu hv => by
            rw [Array.size_push] at hj
            by_cases hlt : j < bags₁.size
            · rw [Array.getElem?_push_lt hlt,← Array.getElem?_eq_getElem hlt] at hu
              rw [Array.getElem?_push_lt (by omega),← Array.getElem?_eq_getElem (by omega)] at hv
              exact hprev j prev u v hlt hpj hu hv
            · have hjeq : j = bags₁.size := by omega
              subst hjeq
              rw [Array.getElem?_push_size] at hu
              rw [hbe,Array.getElem?_push_size] at hv
              rw [hq] at hpj; cases hpj; cases hu; cases hv; exact hpt_q)
  have hinit₁ : (runPlans r₁ ins₁.toArray p.plans #[] o).bags = (evaluatedPrefix r₁ x).bags := by
    unfold evaluatedPrefix; rw [hg₁]
  have hinit₂ : (runPlans r₂ ins₂.toArray p.plans #[] o).bags = (evaluatedPrefix r₂ y).bags := by
    unfold evaluatedPrefix; rw [hg₂]
  unfold evaluatedPrefix
  rw [hg₁,hg₂]; dsimp only
  exact step p.plans #[] #[] o rfl (fun m => by simp) (by simp) hinit₁ hinit₂
    (summarizedOk_empty p) (summarizedOk_empty p) (fun _ _ _ _ h => by cases h)

private theorem filter_intents_agree {p : Program} {xs ys : List Intent}
    (hlen : xs.length = ys.length)
    (hstep : ∀ k (h1 : k < xs.length) (h2 : k < ys.length),
      (xs[k]'h1).sink = (ys[k]'h2).sink ∧
      ∀ s, p.sinks[(xs[k]'h1).sink]? = some s → interpretsCells s = true →
        (xs[k]'h1).rows.map (projRow trustLevel s.ty.input.fields) =
          (ys[k]'h2).rows.map (projRow trustLevel s.ty.input.fields) ∧
        (xs[k]'h1).rows.map (textCells s.ty.input.fields) =
          (ys[k]'h2).rows.map (textCells s.ty.input.fields) ∧
        ((∀ f ∈ s.ty.input.fields, f.label.trust = .trusted) → (xs[k]'h1).rows = (ys[k]'h2).rows)) :
    interpretingIntentsAgree p
      (xs.filter fun x => (p.sinks[x.sink]?.map interpretsCells).getD false)
      (ys.filter fun x => (p.sinks[x.sink]?.map interpretsCells).getD false) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,fun _ h1 => by cases h1⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := hstep 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      have htl := ih (by simpa using hlen) fun k h1 h2 =>
        hstep (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      simp only [List.filter_cons,h0.1]
      cases hkeep : (p.sinks[y.sink]?.map interpretsCells).getD false with
      | false => exact htl
      | true =>
        simp only [↓reduceIte]
        refine ⟨by simp [htl.1],fun k h1 h2 => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨h0.1,fun s hs => ?_⟩
          have his : interpretsCells s = true := by
            rw [h0.1] at hs; simp [hs] at hkeep; exact hkeep
          exact h0.2 s hs his
        | succ k' =>
          simp only [List.getElem_cons_succ]
          exact htl.2 k' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem integrity_control {p : Program} {ctx : Context} {tests : List Environment}
    {a b : Environment} {x y : List SourceResult}
    (hchk : check p (some ctx) = .ok ())
    (hct : controlTrusted p = true)
    (hprep₁ : prepareSources p ctx a = some x) (hprep₂ : prepareSources p ctx b = some y)
    (htrusted : trustedInputs p.sources a.inputs b.inputs)
    (hdb₁ : dbInputsConform p.sources a.inputs) (hdb₂ : dbInputsConform p.sources b.inputs)
    (hcon : constraintTraces p.sources a.inputs = constraintTraces p.sources b.inputs)
    (hval : validationEvents ctx p.sources a.inputs = validationEvents ctx p.sources b.inputs)
    (hperms : a.permutations = b.permutations) (hmacs : a.macs = b.macs)
    (hpt : executionPlanTraces ⟨p,ctx,a,tests⟩ x = executionPlanTraces ⟨p,ctx,b,tests⟩ y) :
    let runA := execute ⟨p,ctx,a,tests⟩
    let runB := execute ⟨p,ctx,b,tests⟩
    runA.targets = runB.targets ∧
    runA.requests = runB.requests ∧
    resultCode runA.result = resultCode runB.result ∧
    interpretingIntentsAgree p (interpretingIntents p runA.result) (interpretingIntents p runB.result) := by
  obtain ⟨htarg,hreq⟩ := interpreting_control p ctx tests a b x y hprep₁ hprep₂ hval
  refine ⟨htarg,hreq,?_⟩
  simp only [controlTrusted,Bool.and_eq_true] at hct
  obtain ⟨⟨hct_src,hct_plans⟩,hct_sinks⟩ := hct
  unfold execute
  simp only [hchk]
  by_cases htl : (tests.length != p.tests.length) = true
  · simp [htl,resultCode,interpretingIntents,emitted,interpretingIntentsAgree]
  · simp only [htl,Bool.false_eq_true,↓reduceIte,hprep₁,hprep₂]
    unfold finish materialize
    have hg := gather_control_eq (l₁ := bottom) (l₂ := bottom) (checked_sources_idx hchk) hct_src htrusted hdb₁ hdb₂ hcon hprep₁ hprep₂
    rcases hg with ⟨e,l₁,l₂,he₁,he₂⟩|⟨ins₁,ins₂,o₁,o₂,hg₁,hg₂,hins⟩
    · simp [evaluatedPrefix,he₁,he₂,Except.map,resultCode,interpretingIntents,emitted,interpretingIntentsAgree]
    · obtain ⟨hsz₁,ho₁⟩ := gather_len_label hg₁
      obtain ⟨hsz₂,ho₂⟩ := gather_len_label hg₂
      have hoeq : o₁ = o₂ := ho₁.trans ho₂.symm
      subst hoeq
      have hrp := runPlans_control_eq hchk hct_plans hprep₁ hprep₂ hg₁ hg₂ hsz₁ hsz₂ hins hperms hmacs hpt
      rcases hrp with ⟨e,l',hs₁,hs₂⟩|⟨l',hs₁,hs₂,hbs₁,hbs₂,hbags⟩
      · simp [hs₁,hs₂,Except.map,resultCode,interpretingIntents,emitted,interpretingIntentsAgree]
      · simp only [hs₁,hs₂,Except.map]
        have htyp₁ : typedBags p (evaluatedPrefix ⟨p,ctx,a,tests⟩ x).bags := live_prefix_schema ⟨p,ctx,a,tests⟩ x hchk hprep₁
        have htyp₂ : typedBags p (evaluatedPrefix ⟨p,ctx,b,tests⟩ y).bags := live_prefix_schema ⟨p,ctx,b,tests⟩ y hchk hprep₂
        have hst := stage_control_eq (idx := 0) (l₁ := l') (l₂ := l') hchk
          (fun s hs => hs) hct_sinks htyp₁ htyp₂ hbs₁ hbs₂ hbags
        rcases hst with ⟨e,d₁,d₂,hst₁,hst₂⟩|⟨is₁,is₂,d₁,d₂,hst₁,hst₂,hilen₁,hilen₂,histep⟩
        · simp [hst₁,hst₂,resultCode,interpretingIntents,emitted,interpretingIntentsAgree]
        · have hdeq : d₁ = d₂ := (stage_label_eq hst₁).trans (stage_label_eq hst₂).symm
          subst hdeq
          simp only [hst₁,hst₂]
          cases testStatus d₁ ((p.tests.zip tests).map fun (t,env) => testRun p ctx t env bottom) with
          | some _ => simp [resultCode,interpretingIntents,emitted,interpretingIntentsAgree]
          | none =>
            refine ⟨rfl,?_⟩
            simp only [interpretingIntents,emitted]
            apply filter_intents_agree (hilen₁.trans hilen₂.symm)
            intro k h1 h2
            have hks : k < p.sinks.length := by omega
            have hsk : p.sinks[k]? = some (p.sinks[k]'hks) := List.getElem?_eq_getElem hks
            have hi1k : is₁[k]? = some (is₁[k]'h1) := List.getElem?_eq_getElem h1
            have hi2k : is₂[k]? = some (is₂[k]'h2) := List.getElem?_eq_getElem h2
            obtain ⟨hsk₁,hsk₂,hpr⟩ := histep k (p.sinks[k]'hks) (is₁[k]'h1) (is₂[k]'h2) hsk hi1k hi2k
            simp only [Nat.zero_add] at hsk₁ hsk₂
            refine ⟨hsk₁.trans hsk₂.symm,fun s hs his => ?_⟩
            have hseq : p.sinks[k]'hks = s := by rw [hsk₁,hsk] at hs; exact Option.some.inj hs
            rw [← hseq] at his ⊢
            have hsk' : p.sinks[k]? = some (p.sinks[k]'hks) := hsk
            have hver := (checked_sink hchk (p.sinks[k]'hks) (List.mem_of_getElem? hsk')).1
            have ⟨hp_eq,htx_eq,hall_eq⟩ := interpreting_text_eq hver his hpr
            refine ⟨hp_eq,htx_eq,fun hall => ?_⟩
            have hst1 := staged hst₁ (is₁[k]'h1) (List.getElem_mem h1)
            have hst2 := staged hst₂ (is₂[k]'h2) (List.getElem_mem h2)
            obtain ⟨j₁,s₁,rows₁,hs₁',hsink₁,hbag₁,hmk₁⟩ := hst1
            obtain ⟨j₂,s₂,rows₂,hs₂',hsink₂,hbag₂,hmk₂⟩ := hst2
            simp only [Nat.zero_add] at hsink₁ hsink₂ hmk₁ hmk₂
            have hj1 : j₁ = k := hsink₁.symm.trans hsk₁
            have hj2 : j₂ = k := hsink₂.symm.trans hsk₂
            rw [hj1,hsk'] at hs₁'; rw [hj2,hsk'] at hs₂'
            cases hs₁'; cases hs₂'
            have ⟨q,hq,hty⟩ : ∃ (q : Plan), p.plans[(p.sinks[k]'hks).plan]? = some q ∧ q.ty = (p.sinks[k]'hks).ty.input := by
              unfold verifySink at hver
              obtain ⟨_,hreq_s,_⟩ := ok_bind hver
              unfold require at hreq_s; split at hreq_s <;> try cases hreq_s
              rename_i hr; simp only [Bool.and_eq_true,beq_iff_eq] at hr
              cases hpq : p.plans[(p.sinks[k]'hks).plan]? with
              | none => simp [hpq] at hr
              | some q => simp [hpq] at hr; exact ⟨q,rfl,hr.1.2⟩
            have htb₁ : typedBag (p.sinks[k]'hks).ty.input rows₁ := hty ▸ typed_lookup htyp₁ hq hbag₁
            have htb₂ : typedBag (p.sinks[k]'hks).ty.input rows₂ := hty ▸ typed_lookup htyp₂ hq hbag₂
            have hdest : ∃ path priv, (p.sinks[k]'hks).ty.destination = .file path priv false := by
              unfold interpretsCells at his
              cases hd : (p.sinks[k]'hks).ty.destination with
              | file path priv san => cases san with | false => exact ⟨path,priv,rfl⟩ | true => simp [hd] at his
              | _ => simp [hd] at his
            obtain ⟨path,priv,hd⟩ := hdest
            have hr1 : (is₁[k]'h1).rows = rows₁ := by
              simp [makeIntent,hd] at hmk₁; exact congrArg Intent.rows (Except.ok.inj hmk₁).symm
            have hr2 : (is₂[k]'h2).rows = rows₂ := by
              simp [makeIntent,hd] at hmk₂; exact congrArg Intent.rows (Except.ok.inj hmk₂).symm
            exact hall_eq (List.all_eq_true.mpr fun f hf => by simp [hall f hf]) (hr1 ▸ htb₁) (hr2 ▸ htb₂)

theorem integrity (p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (trusted : trustedInputs p.sources a.inputs b.inputs)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    safeExecution ⟨p,ctx,a,tests⟩ ∧ safeExecution ⟨p,ctx,b,tests⟩ ∧
    (executionPlanTraces ⟨p,ctx,a,tests⟩ x = executionPlanTraces ⟨p,ctx,b,tests⟩ y →
      ∀ (i : Nat) (q : Plan) (row₁ row₂ : Rows), p.plans[i]? = some q →
        (evaluatedPrefix ⟨p,ctx,a,tests⟩ x).bags[i]? = some row₁ →
        (evaluatedPrefix ⟨p,ctx,b,tests⟩ y).bags[i]? = some row₂ →
        projTable trustLevel q.ty row₁ row₂) ∧
    (controlTrusted p = true →
      dbInputsConform p.sources a.inputs → dbInputsConform p.sources b.inputs →
      constraintTraces p.sources a.inputs = constraintTraces p.sources b.inputs →
      validationEvents ctx p.sources a.inputs = validationEvents ctx p.sources b.inputs →
      executionPlanTraces ⟨p,ctx,a,tests⟩ x = executionPlanTraces ⟨p,ctx,b,tests⟩ y →
      let runA := execute ⟨p,ctx,a,tests⟩
      let runB := execute ⟨p,ctx,b,tests⟩
      runA.targets = runB.targets ∧ runA.requests = runB.requests ∧
      resultCode runA.result = resultCode runB.result ∧
      interpretingIntentsAgree p (interpretingIntents p runA.result) (interpretingIntents p runB.result)) :=
  ⟨execution_safe _,execution_safe _,
   fun hpt => prefix_trust checked left right trusted perms macs hpt,
   fun hct hdb₁ hdb₂ hcon hval hpt =>
     integrity_control checked hct left right trusted hdb₁ hdb₂ hcon hval perms macs hpt⟩

end DanaCore
