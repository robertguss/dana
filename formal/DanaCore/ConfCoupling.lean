import DanaCore.ConfAncestry

namespace DanaCore

abbrev DrawKey := Nat × Nat

def Schedule (keys : List DrawKey) := (key : {k // k ∈ keys}) → draws key.val.2

def permutationsFor {keys} (d : Schedule keys) : List Permutation :=
  keys.attach.map fun k => (k.val.1,k.val.2,(d k).val)

def noShuffleOrderClear (L : TagSet) (p : Program) : Prop :=
  ∀ (i j : Nat) (q prev : Plan), p.plans[i]? = some q → q.op = .shuffle j → p.plans[j]? = some prev →
    q.ty.membership.within L = true → q.ty.order.within L = true → prev.ty.order.within L = true

def noNewlyVisibleRelease (L : TagSet) (p : Program) (ctx : Context) : Prop :=
  ∀ i q before, p.plans[i]? = some q → baselineReleaseType p i q.op ctx = some before →
    newlyVisible L before q.ty = false

theorem runPlans_take_agree (r : Request) (inputs : Array (Rows × Rows))
    (k : Nat) (l₁ l₂ : Label) :
    ∀ m < k,
      (runPlans r inputs (r.program.plans.take k) #[] l₁).bags[m]? =
      (runPlans r inputs r.program.plans #[] l₂).bags[m]? := by
  have aux : ∀ (n : Nat) (ps : List Plan) (bags : Array Rows) (a b : Label),
      ∀ m < bags.size + n,
        (runPlans r inputs (ps.take n) bags a).bags[m]? =
        (runPlans r inputs ps bags b).bags[m]? := by
    intro n
    induction n with
    | zero =>
      intro ps bags a b m hm
      simp only [List.take_zero,runPlans]
      cases hbm : bags[m]? with
      | none => have := Array.getElem?_eq_none_iff.mp hbm; omega
      | some v => exact (runPlans_bags_prefix r inputs ps bags b m v hbm).symm
    | succ n ih =>
      intro ps bags a b m hm
      cases ps with
      | nil => simp [runPlans]
      | cons q qs =>
        simp only [List.take_succ_cons,runPlans]
        cases hev : evalPlan r.program bags.size q inputs bags r.live.permutations r.live.macs with
        | error e => rfl
        | ok rows =>
          exact ih qs (bags.push rows) (a.join q.ty.outcome) (b.join q.ty.outcome) m (by simp; omega)
  intro m hm
  exact aux k r.program.plans #[] l₁ l₂ m (by simpa using hm)

theorem runPlans_take_depends_lt (p : Program) (ctx : Context) (tests : List Environment)
    (env₁ env₂ : Environment) (inputs : Array (Rows × Rows)) (k : Nat) (l : Label)
    (hmacs : env₁.macs = env₂.macs)
    (hperms : ∀ j n, j < k →
      env₁.permutations.filter (fun (x,y,_) => x == j && y == n) =
      env₂.permutations.filter (fun (x,y,_) => x == j && y == n)) :
    (runPlans ⟨p,ctx,env₁,tests⟩ inputs (p.plans.take k) #[] l).bags =
    (runPlans ⟨p,ctx,env₂,tests⟩ inputs (p.plans.take k) #[] l).bags := by
  have aux : ∀ (n : Nat) (ps : List Plan) (bags : Array Rows) (l₀ : Label),
      bags.size + n ≤ k →
      (runPlans ⟨p,ctx,env₁,tests⟩ inputs (ps.take n) bags l₀).bags =
      (runPlans ⟨p,ctx,env₂,tests⟩ inputs (ps.take n) bags l₀).bags := by
    intro n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro ps bags l₀ hle
      cases ps with
      | nil => rfl
      | cons q qs =>
        simp only [List.take_succ_cons,runPlans]
        have hev_eq : evalPlan p bags.size q inputs bags env₁.permutations env₁.macs =
            evalPlan p bags.size q inputs bags env₂.permutations env₂.macs := by
          unfold evalPlan; rw [hmacs]
          cases q.op with
          | shuffle j =>
            dsimp only
            cases hb : bags[j]? with
            | none => rfl
            | some rows =>
              dsimp only [bind,Except.bind,shuffleRows]
              rw [hperms bags.size rows.length (by omega)]
          | _ => rfl
        rw [hev_eq]
        cases evalPlan p bags.size q inputs bags env₂.permutations env₂.macs with
        | error e => rfl
        | ok rows => exact ih qs (bags.push rows) _ (by simp; omega)
  exact aux k p.plans #[] l (by simp)

theorem permutationsFor_filter_unique {keys : List DrawKey} (hnodup : keys.Nodup)
    (d : Schedule keys) (i n : Nat) :
    (permutationsFor d).filter (fun (k,m,_) => k == i && m == n) =
    if h : (i,n) ∈ keys then [(i,n,(d ⟨(i,n),h⟩).val)] else [] := by
  have aux : ∀ (ks : List DrawKey) (sub : ∀ k ∈ ks, k ∈ keys), ks.Nodup →
      (ks.attach.map fun k => (k.val.1,k.val.2,(d ⟨k.val,sub k.val k.property⟩).val)).filter
        (fun (k,m,_) => k == i && m == n) =
      if h : (i,n) ∈ ks then [(i,n,(d ⟨(i,n),sub (i,n) h⟩).val)] else [] := by
    intro ks
    induction ks with
    | nil => intro _ _; simp
    | cons hd tl ih =>
      intro sub hnd
      obtain ⟨hni,htl⟩ := List.nodup_cons.mp hnd
      have hmap : ((hd :: tl).attach.map fun k => (k.val.1,k.val.2,(d ⟨k.val,sub k.val k.property⟩).val)) =
          (hd.1,hd.2,(d ⟨hd,sub hd List.mem_cons_self⟩).val) ::
          (tl.attach.map fun k => (k.val.1,k.val.2,(d ⟨k.val,sub k.val (List.mem_cons_of_mem _ k.property)⟩).val)) := by
        simp [List.attach_cons,List.map_map,Function.comp_def]
      rw [hmap,List.filter_cons]
      have iht := ih (fun k hk => sub k (List.mem_cons_of_mem _ hk)) htl
      by_cases heq : hd = (i,n)
      · subst heq
        simp only [beq_self_eq_true,Bool.and_self,↓reduceIte,List.mem_cons,true_or]
        rw [iht]
        simp only [hni,↓reduceDIte]
      · have hne : (hd.1 == i && hd.2 == n) = false := by
          cases h1 : (hd.1 == i) with
          | false => rfl
          | true =>
            cases h2 : (hd.2 == n) with
            | false => rfl
            | true =>
              have e1 : hd.1 = i := beq_iff_eq.mp h1
              have e2 : hd.2 = n := beq_iff_eq.mp h2
              exact absurd (Prod.ext e1 e2) heq
        simp only [hne,Bool.false_eq_true,↓reduceIte,iht]
        by_cases hmt : (i,n) ∈ tl
        · have hm2 : (i,n) ∈ hd :: tl := List.mem_cons_of_mem _ hmt
          simp only [hmt,hm2,↓reduceDIte]
        · have hm2 : ¬(i,n) ∈ hd :: tl := fun h => by
            rcases List.mem_cons.mp h with h1|h2
            · exact heq h1.symm
            · exact hmt h2
          simp only [hmt,hm2,↓reduceDIte]
  exact aux keys (fun _ h => h) hnodup

theorem drawRows_visible {L : TagSet} {t : TableTy} {a b : Rows} {d₁ : draws a.length} {d₂ : draws b.length}
    (h : drawn L t a d₁ = drawn L t b d₂) :
    (drawRows a d₁).map (visibleRow L t) = (drawRows b d₂).map (visibleRow L t) := by
  have h2 := congrArg (List.filterMap id) h
  simpa [drawRows,drawn,List.map_filterMap,List.filterMap_map,Function.comp_def] using h2

private def causal {keys : List DrawKey} (k : Nat) (F : Schedule keys → Schedule keys) : Prop :=
  ∀ d₁ d₂, (∀ c, c.val.1 < k → d₁ c = d₂ c) → ∀ c, c.val.1 < k → F d₁ c = F d₂ c

private def fixesGe {keys : List DrawKey} (k : Nat) (F : Schedule keys → Schedule keys) : Prop :=
  ∀ d c, k ≤ c.val.1 → F d c = d c

private def fixesFrozen {keys : List DrawKey} (frozen : Nat → Prop)
    (F : Schedule keys → Schedule keys) : Prop :=
  ∀ d c, frozen c.val.1 → F d c = d c

theorem drawRows_eq_of_visible {L : TagSet} {t : TableTy} {a b : Rows}
    (heq : a.map (visibleRow L t) = b.map (visibleRow L t)) (idxs : List Nat) :
    (idxs.filterMap fun k => a[k]?).map (visibleRow L t) =
    (idxs.filterMap fun k => b[k]?).map (visibleRow L t) := by
  induction idxs with
  | nil => rfl
  | cons k ks ih =>
    have hget : a[k]?.map (visibleRow L t) = b[k]?.map (visibleRow L t) := by
      rw [← List.getElem?_map,← List.getElem?_map,heq]
    simp only [List.filterMap_cons]
    cases ha : a[k]? with
    | none =>
      rw [ha] at hget
      cases hb : b[k]? with
      | none => exact ih
      | some vb => rw [hb] at hget; cases hget
    | some va =>
      rw [ha] at hget
      cases hb : b[k]? with
      | none => rw [hb] at hget; cases hget
      | some vb =>
        rw [hb] at hget; injection hget with hv
        simp only [List.map_cons,hv,ih]

private def castDraw {n m : Nat} (h : n = m) (x : draws n) : draws m :=
  ⟨x.val,h ▸ x.property⟩

private theorem castDraw_symm {n m : Nat} (h : n = m) (x : draws n) :
    castDraw h.symm (castDraw h x) = x := Subtype.ext rfl

private theorem castDraw_symm_left {n m : Nat} (h : n = m) (x : draws m) :
    castDraw h (castDraw h.symm x) = x := Subtype.ext rfl

private theorem schedule_val_congr {keys : List DrawKey} (d : Schedule keys) {i n m : Nat}
    (h : n = m) (h1 : (i,n) ∈ keys) (h2 : (i,m) ∈ keys) :
    (d ⟨(i,n),h1⟩).val = (d ⟨(i,m),h2⟩).val := by
  subst h; rfl

theorem shuffle_schedule_coupling_gen {L : TagSet} {p : Program} {ctx : Context}
    {tests : List Environment} {a b : Environment} {x y : List SourceResult}
    {keys : List DrawKey}
    (frozen : Nat → Prop)
    (hchk : check p (some ctx) = .ok ())
    (hleft : prepareSources p a = some x) (hright : prepareSources p b = some y)
    (hsame : lowInputs L p.sources a.inputs b.inputs)
    (hmacs : a.macs = b.macs)
    (hnodup : keys.Nodup)
    (hfrozen_shuf : ∀ (i j : Nat) (q prev : Plan),
      frozen i → p.plans[i]? = some q → q.op = .shuffle j → p.plans[j]? = some prev →
      q.ty.membership.within L = true → q.ty.order.within L = true → prev.ty.order.within L = true)
    (hrel_step : ∀ (d d' : Schedule keys) (i : Nat) (q : Plan) (before : TableTy)
      (row₁ row₂ : Rows),
      p.plans[i]? = some q →
      baselineReleaseType p i q.op ctx = some before →
      newlyVisible L before q.ty = true →
      (∀ c, frozen c.val.1 → d' c = d c) →
      (evaluatedPrefix ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩ x).bags[i]? = some row₁ →
      (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor d'},tests⟩ y).bags[i]? = some row₂ →
      disclosure L q.ty row₁ = disclosure L q.ty row₂)
    (ins₁ ins₂ : List (Rows × Rows)) (o₁ o₂ : Label)
    (hg₁ : gather p.sources x bottom = .ok (ins₁,o₁))
    (hg₂ : gather p.sources y bottom = .ok (ins₂,o₂)) :
    ∃ (F G : Schedule keys → Schedule keys),
      (∀ d, G (F d) = d) ∧ (∀ d, F (G d) = d) ∧
      (∀ d c, frozen c.val.1 → F d c = d c) ∧
      ∀ (d : Schedule keys) (i : Nat) (q : Plan) (row₁ row₂ : Rows),
        p.plans[i]? = some q →
        (evaluatedPrefix ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩ x).bags[i]? = some row₁ →
        (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor (F d)},tests⟩ y).bags[i]? = some row₂ →
        lowTable L q.ty row₁ row₂ := by
  have hins : ∀ (j : Nat) (s : Source) (p₁ p₂ : Rows × Rows), p.sources[j]? = some s →
      ins₁.toArray[j]? = some p₁ → ins₂.toArray[j]? = some p₂ →
      lowTable L s.ty.accepted p₁.1 p₂.1 ∧
      (∀ badTy, s.ty.quarantine = some badTy → lowTable L badTy p₁.2 p₂.2) := by
    intro j s p₁ p₂ hs hi₁ hi₂
    rw [List.getElem?_toArray] at hi₁ hi₂
    have hsrc : ∀ k s', p.sources[k]? = some s' → checkSource p (0 + k) s' (some ctx) = .ok () := fun k s' hk => by
      simpa using (graph_checked hchk).1 (s',k) (List.mem_zipIdx_iff_getElem?.mpr hk)
    exact gather_low hsrc hsame hleft hright hg₁ hg₂ j s p₁ p₂ hs hi₁ hi₂
  let rA : Schedule keys → Request := fun d => ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩
  let rB : Schedule keys → Request := fun d => ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩
  let bagsA : Nat → Schedule keys → Array Rows := fun k d =>
    (runPlans (rA d) ins₁.toArray (p.plans.take k) #[] o₁).bags
  let bagsB : Nat → Schedule keys → Array Rows := fun k d =>
    (runPlans (rB d) ins₂.toArray (p.plans.take k) #[] o₂).bags
  have htypedA : ∀ d, typedBags p (evaluatedPrefix (rA d) x).bags := fun d =>
    live_prefix_schema (rA d) x hchk hleft
  have htypedB : ∀ d, typedBags p (evaluatedPrefix (rB d) y).bags := fun d =>
    live_prefix_schema (rB d) y hchk hright
  have hevalA : ∀ d, evaluatedPrefix (rA d) x = runPlans (rA d) ins₁.toArray p.plans #[] o₁ := fun d => by
    unfold evaluatedPrefix; dsimp only [rA]; rw [hg₁]
  have hevalB : ∀ d, evaluatedPrefix (rB d) y = runPlans (rB d) ins₂.toArray p.plans #[] o₂ := fun d => by
    unfold evaluatedPrefix; dsimp only [rB]; rw [hg₂]
  have hbagsA_eq : ∀ d k m, m < k → (bagsA k d)[m]? = (evaluatedPrefix (rA d) x).bags[m]? := by
    intro d k m hm
    rw [hevalA d]
    exact runPlans_take_agree (rA d) ins₁.toArray k o₁ o₁ m hm
  have hbagsB_eq : ∀ d k m, m < k → (bagsB k d)[m]? = (evaluatedPrefix (rB d) y).bags[m]? := by
    intro d k m hm
    rw [hevalB d]
    exact runPlans_take_agree (rB d) ins₂.toArray k o₂ o₂ m hm
  have hdepA : ∀ k d₁ d₂, (∀ c, c.val.1 < k → d₁ c = d₂ c) → bagsA k d₁ = bagsA k d₂ := by
    intro k d₁ d₂ hlt
    exact runPlans_take_depends_lt p ctx tests _ _ ins₁.toArray k o₁ rfl fun j n hj => by
      rw [permutationsFor_filter_unique hnodup d₁ j n,permutationsFor_filter_unique hnodup d₂ j n]
      split
      · rename_i hm; rw [hlt ⟨(j,n),hm⟩ hj]
      · rfl
  have hdepB : ∀ k d₁ d₂, (∀ c, c.val.1 < k → d₁ c = d₂ c) → bagsB k d₁ = bagsB k d₂ := by
    intro k d₁ d₂ hlt
    exact runPlans_take_depends_lt p ctx tests _ _ ins₂.toArray k o₂ rfl fun j n hj => by
      rw [permutationsFor_filter_unique hnodup d₁ j n,permutationsFor_filter_unique hnodup d₂ j n]
      split
      · rename_i hm; rw [hlt ⟨(j,n),hm⟩ hj]
      · rfl
  have hprefix : ∀ k, k ≤ p.plans.length →
      ∃ (F G : Schedule keys → Schedule keys),
        (∀ d, G (F d) = d) ∧ (∀ d, F (G d) = d) ∧
        causal k F ∧ causal k G ∧ fixesGe k F ∧ fixesGe k G ∧
        fixesFrozen frozen F ∧ fixesFrozen frozen G ∧
        ∀ d i q row₁ row₂, i < k → p.plans[i]? = some q →
          (bagsA k d)[i]? = some row₁ → (bagsB k (F d))[i]? = some row₂ →
          lowTable L q.ty row₁ row₂ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨id,id,fun _ => rfl,fun _ => rfl,
        fun _ _ h c hc => h c hc,fun _ _ h c hc => h c hc,
        fun _ _ _ => rfl,fun _ _ _ => rfl,
        fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ hi => by omega⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Fk,Gk,hGF,hFG,hcaF,hcaG,hfixF,hfixG,hfrF,hfrG,hlow⟩ := ih (by omega)
      have hstep_low : ∀ (F : Schedule keys → Schedule keys),
          (∀ d c, c.val.1 < k → F d c = Fk d c) →
          fixesFrozen frozen F →
          (∀ d j prev row₁ row₂ q, p.plans[k]? = some q → q.op = .shuffle j → p.plans[j]? = some prev →
            q.ty.membership.within L = true → q.ty.order.within L = true →
            (bagsA (k + 1) d)[k]? = some row₁ → (bagsB (k + 1) (F d))[k]? = some row₂ →
            row₁.map (visibleRow L q.ty) = row₂.map (visibleRow L q.ty)) →
          ∀ d i q row₁ row₂, i < k + 1 → p.plans[i]? = some q →
            (bagsA (k + 1) d)[i]? = some row₁ → (bagsB (k + 1) (F d))[i]? = some row₂ →
            lowTable L q.ty row₁ row₂ := by
        intro F hFlt hFfr hshuf_k d i q row₁ row₂ hi hq hb₁ hb₂
        have hbagA_lt : ∀ m < k, (bagsA (k + 1) d)[m]? = (bagsA k d)[m]? := fun m hm => by
          rw [hbagsA_eq d (k + 1) m (by omega),hbagsA_eq d k m hm]
        have hbagB_lt : ∀ m < k, (bagsB (k + 1) (F d))[m]? = (bagsB k (Fk d))[m]? := fun m hm => by
          rw [hbagsB_eq (F d) (k + 1) m (by omega),← hbagsB_eq (F d) k m hm,
            hdepB k (F d) (Fk d) (hFlt d)]
        by_cases hik : i < k
        · rw [hbagA_lt i hik] at hb₁; rw [hbagB_lt i hik] at hb₂
          exact hlow d i q row₁ row₂ hik hq hb₁ hb₂
        · have heqi : i = k := by omega
          subst heqi
          have hb₁' : (evaluatedPrefix (rA d) x).bags[i]? = some row₁ := by
            rwa [← hbagsA_eq d (i + 1) i (Nat.lt_succ_self i)]
          have hb₂' : (evaluatedPrefix (rB (F d)) y).bags[i]? = some row₂ := by
            rwa [← hbagsB_eq (F d) (i + 1) i (Nat.lt_succ_self i)]
          have hrun₁ : (runPlans (rA d) ins₁.toArray p.plans #[] o₁).bags[i]? = some row₁ := by
            rwa [← hevalA d]
          have hrun₂ : (runPlans (rB (F d)) ins₂.toArray p.plans #[] o₂).bags[i]? = some row₂ := by
            rwa [← hevalB (F d)]
          obtain ⟨pre₁,hsz₁,hpre₁,hev₁⟩ := runPlans_step_eq (rA d) ins₁.toArray 0 p.plans #[] o₁ rfl
            (fun m => by simp [rA]) i q row₁ (Nat.zero_le i) (by simpa [rA] using hq) hrun₁
          obtain ⟨pre₂,hsz₂,hpre₂,hev₂⟩ := runPlans_step_eq (rB (F d)) ins₂.toArray 0 p.plans #[] o₂ rfl
            (fun m => by simp [rB]) i q row₂ (Nat.zero_le i) (by simpa [rB] using hq) hrun₂
          have htpre₁ : typedBags p pre₁ := by
            intro m r hm
            have hm_lt : m < i := by have := (Array.getElem?_eq_some_iff.mp hm).1; omega
            rw [hpre₁ m hm_lt,← hevalA d] at hm
            exact htypedA d m r hm
          have htpre₂ : typedBags p pre₂ := by
            intro m r hm
            have hm_lt : m < i := by have := (Array.getElem?_eq_some_iff.mp hm).1; omega
            rw [hpre₂ m hm_lt,← hevalB (F d)] at hm
            exact htypedB (F d) m r hm
          have hprev_k : ∀ (j : Nat) (prev : Plan) (r₁ r₂ : Rows), j < i → p.plans[j]? = some prev →
              pre₁[j]? = some r₁ → pre₂[j]? = some r₂ → lowTable L prev.ty r₁ r₂ := by
            intro j prev r₁ r₂ hj hpj hp₁ hp₂
            rw [hpre₁ j hj,← hevalA d] at hp₁; rw [hpre₂ j hj,← hevalB (F d)] at hp₂
            have h1 : (bagsA i d)[j]? = some r₁ := by rw [hbagsA_eq d i j hj]; exact hp₁
            have h2 : (bagsB i (Fk d))[j]? = some r₂ := by
              rw [← hdepB i (F d) (Fk d) (hFlt d),hbagsB_eq (F d) i j hj]; exact hp₂
            exact hlow d j prev r₁ r₂ hj hpj h1 h2
          exact evalPlan_conf_step hchk hq htpre₁ htpre₂ hins hprev_k hmacs hev₁ hev₂
            (fun before hbase hnew => hrel_step d (F d) i q before row₁ row₂ hq hbase hnew (hFfr d) hb₁' hb₂')
            (fun j prev hop hpj hm ho => hshuf_k d j prev row₁ row₂ q hq hop hpj hm ho hb₁ hb₂)
      cases hqk : p.plans[k]? with
      | none => have := List.getElem?_eq_none_iff.mp hqk; omega
      | some q =>
        cases hop : q.op with
        | shuffle j =>
          have hinf := (graph_checked hchk).2 (q,k) (List.mem_zipIdx_iff_getElem?.mpr hqk)
          obtain ⟨raw,hraw,hfs,hm,ho,_,_⟩ := inferPlan_raw_fields hinf
          rw [hop] at hraw; unfold inferRaw releaseType at hraw
          simp only [releasePoint,Option.getD_some] at hraw
          cases hpt : (p.plans.take k)[j]? with
          | none => rw [hpt] at hraw; cases hraw
          | some prev =>
            rw [hpt] at hraw; dsimp only at hraw
            obtain ⟨tags,_,hraw⟩ := ok_bind hraw
            unfold authorize at hraw; split at hraw <;> try cases hraw
            have hj : j < k := by have := (List.getElem?_eq_some_iff.mp hpt).1; rw [List.length_take] at this; omega
            have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at hpt
            have hvis_eq : visibleRow L q.ty = visibleRow L prev.ty := by funext r; unfold visibleRow; rw [hfs]
            by_cases hcoupl : q.ty.membership.within L = true ∧ q.ty.order.within L = true ∧ prev.ty.order.within L = false
            · obtain ⟨hqm,hqo,hpo⟩ := hcoupl
              have hpm : prev.ty.membership.within L = true := by rwa [← hm]
              have hex_coup : ∀ (ra rb : Rows), (ra.map (visibleRow L prev.ty)).Perm (rb.map (visibleRow L prev.ty)) →
                  ∃ p : (draws ra.length → draws rb.length) × (draws rb.length → draws ra.length),
                    (∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y) ∧
                    ∀ x, drawn L prev.ty ra x = drawn L prev.ty rb (p.1 x) := by
                intro ra rb hp
                obtain ⟨f,g,hl,hr,heq⟩ := uniform_coupling L prev.ty ra rb hp
                exact ⟨(f,g),hl,hr,heq⟩
              let pairAt : Rows → Rows →
                  Option (Σ (n : Nat), {p : (draws n → draws n) × (draws n → draws n) //
                    (∀ x, p.2 (p.1 x) = x) ∧ (∀ y, p.1 (p.2 y) = y)}) := fun ra rb =>
                if hp : (ra.map (visibleRow L prev.ty)).Perm (rb.map (visibleRow L prev.ty)) then
                  have hlen : ra.length = rb.length := by
                    have := hp.length_eq; simpa using this
                  let fg := Classical.choose (hex_coup ra rb hp)
                  let hfg := Classical.choose_spec (hex_coup ra rb hp)
                  some ⟨ra.length,⟨(fun x => castDraw hlen.symm (fg.1 x),fun y => fg.2 (castDraw hlen y)),
                    fun x => by dsimp only; rw [castDraw_symm_left]; exact hfg.1 x,
                    fun y => by dsimp only; rw [hfg.2.1,castDraw_symm]⟩⟩
                else none
              let fwd : Schedule keys → Schedule keys := fun d c =>
                if hck : c.val.1 = k then
                  match (bagsA k d)[j]?,(bagsB k (Fk d))[j]? with
                  | some ra,some rb =>
                    match pairAt ra rb with
                    | some ⟨n,fg⟩ =>
                      if hn : c.val.2 = n then castDraw hn.symm (fg.val.1 (castDraw hn (d c))) else d c
                    | none => d c
                  | _,_ => d c
                else Fk d c
              let bwd : Schedule keys → Schedule keys := fun d c =>
                if hck : c.val.1 = k then
                  match (bagsA k (Gk d))[j]?,(bagsB k d)[j]? with
                  | some ra,some rb =>
                    match pairAt ra rb with
                    | some ⟨n,fg⟩ =>
                      if hn : c.val.2 = n then castDraw hn.symm (fg.val.2 (castDraw hn (d c))) else d c
                    | none => d c
                  | _,_ => d c
                else Gk d c
              have hfwd_lt : ∀ d c, c.val.1 < k → fwd d c = Fk d c := fun d c hc => by
                have hne : c.val.1 ≠ k := by omega
                dsimp only [fwd]; simp only [hne,↓reduceDIte]
              have hbwd_lt : ∀ d c, c.val.1 < k → bwd d c = Gk d c := fun d c hc => by
                have hne : c.val.1 ≠ k := by omega
                dsimp only [bwd]; simp only [hne,↓reduceDIte]
              have hGF' : ∀ d, bwd (fwd d) = d := by
                intro d; funext c
                have hlt_eq : ∀ c', c'.val.1 < k → Gk (fwd d) c' = d c' := fun c' hc' => by
                  rw [hcaG (fwd d) (Fk d) (hfwd_lt d) c' hc',hGF d]
                by_cases hck : c.val.1 = k
                · dsimp only [bwd,fwd]
                  simp only [hck,↓reduceDIte]
                  rw [hdepA k (Gk (fwd d)) d hlt_eq,hdepB k (fwd d) (Fk d) (hfwd_lt d)]
                  cases hA : (bagsA k d)[j]? with
                  | none => rfl
                  | some ra =>
                    cases hB : (bagsB k (Fk d))[j]? with
                    | none => rfl
                    | some rb =>
                      dsimp only
                      cases hpa : pairAt ra rb with
                      | none => rfl
                      | some sp =>
                        rcases sp with ⟨n,fg⟩
                        dsimp only
                        by_cases hn : c.val.2 = n
                        · simp only [hn,↓reduceDIte]; rw [castDraw_symm_left,fg.property.1,castDraw_symm]
                        · simp only [hn,↓reduceDIte]
                · dsimp only [bwd]
                  simp only [hck,↓reduceDIte]
                  by_cases hlt : c.val.1 < k
                  · exact hlt_eq c hlt
                  · rw [hfixG (fwd d) c (by omega)]
                    dsimp only [fwd]; simp only [hck,↓reduceDIte]; exact hfixF d c (by omega)
              have hFG' : ∀ d, fwd (bwd d) = d := by
                intro d; funext c
                have hlt_eq : ∀ c', c'.val.1 < k → Fk (bwd d) c' = d c' := fun c' hc' => by
                  rw [hcaF (bwd d) (Gk d) (hbwd_lt d) c' hc',hFG d]
                by_cases hck : c.val.1 = k
                · dsimp only [fwd,bwd]
                  simp only [hck,↓reduceDIte]
                  rw [hdepA k (bwd d) (Gk d) (hbwd_lt d),hdepB k (Fk (bwd d)) d hlt_eq]
                  cases hA : (bagsA k (Gk d))[j]? with
                  | none => rfl
                  | some ra =>
                    cases hB : (bagsB k d)[j]? with
                    | none => rfl
                    | some rb =>
                      dsimp only
                      cases hpa : pairAt ra rb with
                      | none => rfl
                      | some sp =>
                        rcases sp with ⟨n,fg⟩
                        dsimp only
                        by_cases hn : c.val.2 = n
                        · simp only [hn,↓reduceDIte]; rw [castDraw_symm_left,fg.property.2,castDraw_symm]
                        · simp only [hn,↓reduceDIte]
                · dsimp only [fwd]
                  simp only [hck,↓reduceDIte]
                  by_cases hlt : c.val.1 < k
                  · exact hlt_eq c hlt
                  · rw [hfixF (bwd d) c (by omega)]
                    dsimp only [bwd]; simp only [hck,↓reduceDIte]; exact hfixG d c (by omega)
              have hcaF' : causal (k + 1) fwd := by
                intro d₁ d₂ hlt c hc
                by_cases hck : c.val.1 = k
                · dsimp only [fwd]; simp only [hck,↓reduceDIte]
                  have hlt' : ∀ c', c'.val.1 < k → d₁ c' = d₂ c' := fun c' hc' => hlt c' (by omega)
                  rw [hdepA k d₁ d₂ hlt',hdepB k (Fk d₁) (Fk d₂) (hcaF d₁ d₂ hlt'),hlt c hc]
                · rw [hfwd_lt d₁ c (by omega),hfwd_lt d₂ c (by omega)]
                  exact hcaF d₁ d₂ (fun c' hc' => hlt c' (by omega)) c (by omega)
              have hcaG' : causal (k + 1) bwd := by
                intro d₁ d₂ hlt c hc
                by_cases hck : c.val.1 = k
                · dsimp only [bwd]; simp only [hck,↓reduceDIte]
                  have hlt' : ∀ c', c'.val.1 < k → d₁ c' = d₂ c' := fun c' hc' => hlt c' (by omega)
                  rw [hdepA k (Gk d₁) (Gk d₂) (hcaG d₁ d₂ hlt'),hdepB k d₁ d₂ hlt',hlt c hc]
                · rw [hbwd_lt d₁ c (by omega),hbwd_lt d₂ c (by omega)]
                  exact hcaG d₁ d₂ (fun c' hc' => hlt c' (by omega)) c (by omega)
              have hfixF' : fixesGe (k + 1) fwd := fun d c hc => by
                have hne : c.val.1 ≠ k := by omega
                dsimp only [fwd]; simp only [hne,↓reduceDIte]; exact hfixF d c (by omega)
              have hfixG' : fixesGe (k + 1) bwd := fun d c hc => by
                have hne : c.val.1 ≠ k := by omega
                dsimp only [bwd]; simp only [hne,↓reduceDIte]; exact hfixG d c (by omega)
              have hnot_fr : ¬ frozen k := fun hfk => by
                have := hfrozen_shuf k j q prev hfk hqk hop hpj hqm hqo
                rw [hpo] at this; cases this
              have hfrF' : fixesFrozen frozen fwd := fun d c hfc => by
                have hne : c.val.1 ≠ k := fun heq => hnot_fr (heq ▸ hfc)
                dsimp only [fwd]; simp only [hne,↓reduceDIte]; exact hfrF d c hfc
              have hfrG' : fixesFrozen frozen bwd := fun d c hfc => by
                have hne : c.val.1 ≠ k := fun heq => hnot_fr (heq ▸ hfc)
                dsimp only [bwd]; simp only [hne,↓reduceDIte]; exact hfrG d c hfc
              refine ⟨fwd,bwd,hGF',hFG',hcaF',hcaG',hfixF',hfixG',hfrF',hfrG',?_⟩
              apply hstep_low fwd hfwd_lt hfrF'
              intro d j' prev' row₁ row₂ q' hqk' hop' hpj' _ _ hb₁ hb₂
              rw [hqk] at hqk'; injection hqk' with hqq; subst hqq
              rw [hop] at hop'; injection hop' with hjj; subst hjj
              rw [hpj] at hpj'; injection hpj' with hpp; subst hpp
              have hrun₁ : (runPlans (rA d) ins₁.toArray p.plans #[] o₁).bags[k]? = some row₁ := by
                have := hbagsA_eq d (k + 1) k (Nat.lt_succ_self k); rw [hb₁,hevalA d] at this; exact this.symm
              have hrun₂ : (runPlans (rB (fwd d)) ins₂.toArray p.plans #[] o₂).bags[k]? = some row₂ := by
                have := hbagsB_eq (fwd d) (k + 1) k (Nat.lt_succ_self k); rw [hb₂,hevalB (fwd d)] at this; exact this.symm
              obtain ⟨pre₁,_,hpre₁,hev₁⟩ := runPlans_step_eq (rA d) ins₁.toArray 0 p.plans #[] o₁ rfl
                (fun m => by simp [rA]) k q row₁ (Nat.zero_le k) (by simpa [rA] using hqk) hrun₁
              obtain ⟨pre₂,_,hpre₂,hev₂⟩ := runPlans_step_eq (rB (fwd d)) ins₂.toArray 0 p.plans #[] o₂ rfl
                (fun m => by simp [rB]) k q row₂ (Nat.zero_le k) (by simpa [rB] using hqk) hrun₂
              unfold evalPlan at hev₁ hev₂; rw [hop] at hev₁ hev₂; dsimp only at hev₁ hev₂
              obtain ⟨ra,hra,hev₁⟩ := eval_bags_lookup hev₁
              obtain ⟨rb,hrb,hev₂⟩ := eval_bags_lookup hev₂
              have hra_k : (bagsA k d)[j]? = some ra := by
                rw [hbagsA_eq d k j hj,hevalA d]; rw [hpre₁ j hj] at hra; exact hra
              have hrb_k : (bagsB k (Fk d))[j]? = some rb := by
                rw [← hdepB k (fwd d) (Fk d) (hfwd_lt d),hbagsB_eq (fwd d) k j hj,hevalB (fwd d)]
                rw [hpre₂ j hj] at hrb; exact hrb
              have hperm : (ra.map (visibleRow L prev.ty)).Perm (rb.map (visibleRow L prev.ty)) := by
                have := hlow d j prev ra rb hj hpj hra_k hrb_k hpm
                simpa [hpo] using this
              have hlen : ra.length = rb.length := by have := hperm.length_eq; simpa using this
              dsimp only [rA,rB] at hev₁ hev₂
              unfold shuffleRows at hev₁ hev₂
              rw [permutationsFor_filter_unique hnodup d k ra.length] at hev₁
              rw [permutationsFor_filter_unique hnodup (fwd d) k rb.length] at hev₂
              by_cases hmem_k : (k,ra.length) ∈ keys
              · have hmem_k2 : (k,rb.length) ∈ keys := by rwa [← hlen]
                simp only [hmem_k,↓reduceDIte] at hev₁
                simp only [hmem_k2,↓reduceDIte] at hev₂
                rw [sorted_draw,beq_self_eq_true] at hev₁ hev₂
                simp only [↓reduceIte] at hev₁ hev₂
                injection hev₁ with e₁; injection hev₂ with e₂; subst e₁; subst e₂
                have hfwd_val : (fwd d ⟨(k,rb.length),hmem_k2⟩).val =
                    ((Classical.choose (hex_coup ra rb hperm)).1 (d ⟨(k,ra.length),hmem_k⟩)).val := by
                  dsimp only [fwd]
                  simp only [↓reduceDIte]
                  rw [hra_k,hrb_k]
                  dsimp only [pairAt]
                  simp only [hperm,↓reduceDIte]
                  simp only [hlen.symm,↓reduceDIte]
                  have heq_in : castDraw hlen.symm (d ⟨(k,rb.length),hmem_k2⟩) = d ⟨(k,ra.length),hmem_k⟩ :=
                    Subtype.ext (schedule_val_congr d hlen hmem_k hmem_k2).symm
                  rw [heq_in]
                  rfl
                rw [hvis_eq]
                have hspec := (Classical.choose_spec (hex_coup ra rb hperm)).2.2 (d ⟨(k,ra.length),hmem_k⟩)
                have hdrawn := drawRows_visible hspec
                simpa [drawRows,hfwd_val] using hdrawn
              · simp only [hmem_k,↓reduceDIte] at hev₁; cases hev₁
            · refine ⟨Fk,Gk,hGF,hFG,fun d₁ d₂ hlt c hc => ?_,fun d₁ d₂ hlt c hc => ?_,
                fun d c hc => hfixF d c (by omega),fun d c hc => hfixG d c (by omega),hfrF,hfrG,?_⟩
              · by_cases hck : c.val.1 < k
                · exact hcaF d₁ d₂ (fun c' hc' => hlt c' (by omega)) c hck
                · rw [hfixF d₁ c (by omega),hfixF d₂ c (by omega)]; exact hlt c hc
              · by_cases hck : c.val.1 < k
                · exact hcaG d₁ d₂ (fun c' hc' => hlt c' (by omega)) c hck
                · rw [hfixG d₁ c (by omega),hfixG d₂ c (by omega)]; exact hlt c hc
              · apply hstep_low Fk (fun _ _ _ => rfl) hfrF
                intro d j' prev' row₁ row₂ q' hqk' hop' hpj' hqm hqo hb₁ hb₂
                rw [hqk] at hqk'; injection hqk' with hqq; subst hqq
                rw [hop] at hop'; injection hop' with hjj; subst hjj
                rw [hpj] at hpj'; injection hpj' with hpp; subst hpp
                have hpo : prev.ty.order.within L = true := by
                  cases h : prev.ty.order.within L with
                  | true => rfl
                  | false => exact absurd ⟨hqm,hqo,h⟩ hcoupl
                have hrun₁ : (runPlans (rA d) ins₁.toArray p.plans #[] o₁).bags[k]? = some row₁ := by
                  have := hbagsA_eq d (k + 1) k (Nat.lt_succ_self k); rw [hb₁,hevalA d] at this; exact this.symm
                have hrun₂ : (runPlans (rB (Fk d)) ins₂.toArray p.plans #[] o₂).bags[k]? = some row₂ := by
                  have := hbagsB_eq (Fk d) (k + 1) k (Nat.lt_succ_self k); rw [hb₂,hevalB (Fk d)] at this; exact this.symm
                obtain ⟨pre₁,_,hpre₁,hev₁⟩ := runPlans_step_eq (rA d) ins₁.toArray 0 p.plans #[] o₁ rfl
                  (fun m => by simp [rA]) k q row₁ (Nat.zero_le k) (by simpa [rA] using hqk) hrun₁
                obtain ⟨pre₂,_,hpre₂,hev₂⟩ := runPlans_step_eq (rB (Fk d)) ins₂.toArray 0 p.plans #[] o₂ rfl
                  (fun m => by simp [rB]) k q row₂ (Nat.zero_le k) (by simpa [rB] using hqk) hrun₂
                unfold evalPlan at hev₁ hev₂; rw [hop] at hev₁ hev₂; dsimp only at hev₁ hev₂
                obtain ⟨ra,hra,hev₁⟩ := eval_bags_lookup hev₁
                obtain ⟨rb,hrb,hev₂⟩ := eval_bags_lookup hev₂
                have hra_k : (bagsA k d)[j]? = some ra := by
                  rw [hbagsA_eq d k j hj,hevalA d]; rw [hpre₁ j hj] at hra; exact hra
                have hrb_k : (bagsB k (Fk d))[j]? = some rb := by
                  rw [hbagsB_eq (Fk d) k j hj,hevalB (Fk d)]; rw [hpre₂ j hj] at hrb; exact hrb
                have heq_vis : ra.map (visibleRow L prev.ty) = rb.map (visibleRow L prev.ty) := by
                  have := hlow d j prev ra rb hj hpj hra_k hrb_k (by rwa [← hm])
                  simpa [hpo] using this
                have hlen : ra.length = rb.length := by have := congrArg List.length heq_vis; simpa using this
                dsimp only [rA,rB] at hev₁ hev₂
                unfold shuffleRows at hev₁ hev₂
                rw [permutationsFor_filter_unique hnodup d k ra.length] at hev₁
                rw [permutationsFor_filter_unique hnodup (Fk d) k rb.length] at hev₂
                by_cases hmem_k : (k,ra.length) ∈ keys
                · have hmem_k2 : (k,rb.length) ∈ keys := by rwa [← hlen]
                  simp only [hmem_k,↓reduceDIte] at hev₁
                  simp only [hmem_k2,↓reduceDIte] at hev₂
                  rw [sorted_draw,beq_self_eq_true] at hev₁ hev₂
                  simp only [↓reduceIte] at hev₁ hev₂
                  injection hev₁ with e₁; injection hev₂ with e₂; subst e₁; subst e₂
                  have hsame_draw : (Fk d ⟨(k,rb.length),hmem_k2⟩).val = (d ⟨(k,ra.length),hmem_k⟩).val := by
                    rw [hfixF d ⟨(k,rb.length),hmem_k2⟩ (Nat.le_refl k)]
                    exact (schedule_val_congr d hlen hmem_k hmem_k2).symm
                  rw [hvis_eq,hsame_draw]
                  exact drawRows_eq_of_visible heq_vis _
                · simp only [hmem_k,↓reduceDIte] at hev₁; cases hev₁
        | _ =>
          refine ⟨Fk,Gk,hGF,hFG,fun d₁ d₂ hlt c hc => ?_,fun d₁ d₂ hlt c hc => ?_,
            fun d c hc => hfixF d c (by omega),fun d c hc => hfixG d c (by omega),hfrF,hfrG,?_⟩
          · by_cases hck : c.val.1 < k
            · exact hcaF d₁ d₂ (fun c' hc' => hlt c' (by omega)) c hck
            · rw [hfixF d₁ c (by omega),hfixF d₂ c (by omega)]; exact hlt c hc
          · by_cases hck : c.val.1 < k
            · exact hcaG d₁ d₂ (fun c' hc' => hlt c' (by omega)) c hck
            · rw [hfixG d₁ c (by omega),hfixG d₂ c (by omega)]; exact hlt c hc
          · apply hstep_low Fk (fun _ _ _ => rfl) hfrF
            intro _ _ _ _ _ q' hqk' hop'
            rw [hqk] at hqk'; injection hqk' with hqq; subst hqq
            rw [hop] at hop'; cases hop'
  obtain ⟨F,G,hGF,hFG,_,_,_,_,hfrF,_,hlow⟩ := hprefix p.plans.length (Nat.le_refl _)
  refine ⟨F,G,hGF,hFG,hfrF,fun d i q row₁ row₂ hq hb₁ hb₂ => ?_⟩
  have hilt : i < p.plans.length := (List.getElem?_eq_some_iff.mp hq).1
  rw [← hbagsA_eq d p.plans.length i hilt] at hb₁
  rw [← hbagsB_eq (F d) p.plans.length i hilt] at hb₂
  exact hlow d i q row₁ row₂ hilt hq hb₁ hb₂

theorem shuffle_schedule_coupling {L : TagSet} {p : Program} {ctx : Context}
    {tests : List Environment} {a b : Environment} {x y : List SourceResult}
    {keys : List DrawKey}
    (hchk : check p (some ctx) = .ok ())
    (hleft : prepareSources p a = some x) (hright : prepareSources p b = some y)
    (hsame : lowInputs L p.sources a.inputs b.inputs)
    (hmacs : a.macs = b.macs)
    (hnodup : keys.Nodup)
    (hnodet : noNewlyVisibleRelease L p ctx)
    (ins₁ ins₂ : List (Rows × Rows)) (o₁ o₂ : Label)
    (hg₁ : gather p.sources x bottom = .ok (ins₁,o₁))
    (hg₂ : gather p.sources y bottom = .ok (ins₂,o₂)) :
    ∃ (F G : Schedule keys → Schedule keys),
      (∀ d, G (F d) = d) ∧ (∀ d, F (G d) = d) ∧
      ∀ (d : Schedule keys) (i : Nat) (q : Plan) (row₁ row₂ : Rows),
        p.plans[i]? = some q →
        (evaluatedPrefix ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩ x).bags[i]? = some row₁ →
        (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor (F d)},tests⟩ y).bags[i]? = some row₂ →
        lowTable L q.ty row₁ row₂ := by
  obtain ⟨F,G,hGF,hFG,_,hlow⟩ := shuffle_schedule_coupling_gen (fun _ => False) hchk hleft hright hsame hmacs hnodup
    (fun _ _ _ _ hf => False.elim hf)
    (fun _ _ i q before _ _ hq hbase hnew _ _ _ => absurd hnew (by rw [hnodet i q before hq hbase]; decide))
    ins₁ ins₂ o₁ o₂ hg₁ hg₂
  exact ⟨F,G,hGF,hFG,hlow⟩

theorem shuffle_schedule_coupling_released {L : TagSet} {p : Program} {ctx : Context}
    {tests : List Environment} {a b : Environment} {x y : List SourceResult}
    {keys : List DrawKey}
    (hchk : check p (some ctx) = .ok ())
    (hleft : prepareSources p a = some x) (hright : prepareSources p b = some y)
    (htests : tests.length = p.tests.length)
    (hsame : lowInputs L p.sources a.inputs b.inputs)
    (hmacs : a.macs = b.macs)
    (hnodup : keys.Nodup)
    (hnoshuf : noShuffleInReleaseAncestors L p ctx)
    (hrel : ∀ d : Schedule keys,
      releaseTrace L ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩ =
        releaseTrace L ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩)
    (hsizeB : ∀ d : Schedule keys,
      (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩ y).bags.size = p.plans.length)
    (ins₁ ins₂ : List (Rows × Rows)) (o₁ o₂ : Label)
    (hg₁ : gather p.sources x bottom = .ok (ins₁,o₁))
    (hg₂ : gather p.sources y bottom = .ok (ins₂,o₂)) :
    ∃ (F G : Schedule keys → Schedule keys),
      (∀ d, G (F d) = d) ∧ (∀ d, F (G d) = d) ∧
      (∀ d c, isReleaseAncestor L p ctx c.val.1 → F d c = d c) ∧
      ∀ (d : Schedule keys) (i : Nat) (q : Plan) (row₁ row₂ : Rows),
        p.plans[i]? = some q →
        (evaluatedPrefix ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩ x).bags[i]? = some row₁ →
        (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor (F d)},tests⟩ y).bags[i]? = some row₂ →
        lowTable L q.ty row₁ row₂ := by
  apply shuffle_schedule_coupling_gen (isReleaseAncestor L p ctx) hchk hleft hright hsame hmacs hnodup hnoshuf
    _ ins₁ ins₂ o₁ o₂ hg₁ hg₂
  intro d d' i q before row₁ row₂ hq hbase hnew hagree hb₁ hb₂
  have hilt : i < p.plans.length := (List.getElem?_eq_some_iff.mp hq).1
  have hltB : i < (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩ y).bags.size := by
    rw [hsizeB d]; exact hilt
  let row₂_d := (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩ y).bags[i]'hltB
  have hb₂_d : (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩ y).bags[i]? = some row₂_d :=
    Array.getElem?_eq_getElem hltB
  have hrun₂ : (runPlans ⟨p,ctx,{b with permutations := permutationsFor d'},tests⟩ ins₂.toArray p.plans #[] o₂).bags[i]? = some row₂ := by
    unfold evaluatedPrefix at hb₂; rw [hg₂] at hb₂; exact hb₂
  have hrun₂_d : (runPlans ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩ ins₂.toArray p.plans #[] o₂).bags[i]? = some row₂_d := by
    unfold evaluatedPrefix at hb₂_d; rw [hg₂] at hb₂_d; exact hb₂_d
  have hrow_eq : row₂ = row₂_d :=
    bag_independent_of_non_ancestor_perms
      (env₁ := {b with permutations := permutationsFor d'})
      (env₂ := {b with permutations := permutationsFor d})
      rfl (fun m n hanc => by
        rw [permutationsFor_filter_unique hnodup d' m n, permutationsFor_filter_unique hnodup d m n]
        split
        · rename_i hm
          have hfr : isReleaseAncestor L p ctx m := ⟨i, ⟨q, before, hq, hbase, hnew⟩, hanc⟩
          rw [hagree ⟨(m, n), hm⟩ hfr]
        · rfl) hrun₂ hrun₂_d
  have hinf : inferPlan p i q.op (some ctx) = .ok q.ty :=
    (graph_checked hchk).2 (q,i) (List.mem_zipIdx_iff_getElem?.mpr hq)
  obtain ⟨raw,hraw,hfl,hm,_,_,_⟩ := inferPlan_raw_fields hinf
  have hrelty : releaseType p i q.op (some ctx) = .ok raw := by
    unfold baselineReleaseType at hbase
    cases hop : q.op <;> simp [hop,releasePoint] at hbase
    all_goals unfold inferRaw at hraw; rw [hop] at hraw; exact hraw
  obtain ⟨before',hbase',happ_imp⟩ := release_baseline_facts hrelty
  rw [hbase] at hbase'; injection hbase' with hbe; subst hbe
  have hnew_raw : newlyVisible L before raw = true := by
    unfold newlyVisible at hnew ⊢; rw [← hm,← hfl]; exact hnew
  have happ : ctx.approvals.any (·.1 == i) = true := happ_imp L hnew_raw
  have hm₁ := (releaseTrace_mem_unique (r := ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩)
    hchk hleft htests happ hq hbase hnew hb₁).1
  rw [hrel d] at hm₁
  rw [hrow_eq]
  exact (releaseTrace_mem_unique (r := ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩)
    hchk hright htests happ hq hbase hnew hb₂_d).2 _ hm₁

end DanaCore
