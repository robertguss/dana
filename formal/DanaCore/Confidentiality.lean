import DanaCore.ConfCoupling
import DanaCore.SinkSafety

namespace DanaCore

theorem protected_transcript (handle L p) (a b : Execution)
    (hidden : (jobOutcome p).within L = false) :
    observe handle L p a = observe handle L p b := by
  simp [observe,transcript,hidden]

theorem plans_depend_on_prepared (p ctx tests a b inputs remaining bags l)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    runPlans ⟨p,ctx,a,tests⟩ inputs remaining bags l =
      runPlans ⟨p,ctx,b,tests⟩ inputs remaining bags l := by
  induction remaining generalizing bags l with
  | nil => rfl
  | cons q qs ih =>
    simp only [runPlans,perms,macs]
    split
    · rfl
    · exact ih _ _

theorem same_prefix (p ctx tests a b sources)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    evaluatedPrefix ⟨p,ctx,a,tests⟩ sources = evaluatedPrefix ⟨p,ctx,b,tests⟩ sources := by
  simp only [evaluatedPrefix]
  split
  · rfl
  · exact plans_depend_on_prepared _ _ _ _ _ _ _ _ _ perms macs

theorem same_preparation (p ctx tests a b sources)
    (left : prepareSources p a = some sources) (right : prepareSources p b = some sources)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    execute ⟨p,ctx,a,tests⟩ = execute ⟨p,ctx,b,tests⟩ := by
  have same := same_prefix p ctx tests a b sources perms macs
  simp only [execute,left,right,finish,materialize,same]

theorem observer_noninterference (handle L p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p a = some x) (right : prepareSources p b = some y)
    (same : lowInputs L p.sources a.inputs b.inputs)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    observe handle L p (execute ⟨p,ctx,a,tests⟩) = observe handle L p (execute ⟨p,ctx,b,tests⟩) := by
  cases visible : (jobOutcome p).within L with
  | false => exact protected_transcript _ _ _ _ _ visible
  | true =>
    have eq := public_preparation _ _ _ _ _ _ _ (job_sources checked visible) same left right
    subst y
    rw [same_preparation _ _ _ _ _ _ left right perms macs]

def sampled (handle L p ctx tests) (env : Environment) {keys} (d : Schedule keys) :=
  observe handle L p (execute ⟨p,ctx,{env with permutations := permutationsFor d},tests⟩)

def uniformEquivalent {α β : Type} (f g : α → β) :=
  ∃ forward backward : α → α, (∀ x, backward (forward x) = x) ∧
    (∀ y, forward (backward y) = y) ∧ ∀ x, f x = g (forward x)

theorem transcript_independence (handle L p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p a = some x) (right : prepareSources p b = some y)
    (same : lowInputs L p.sources a.inputs b.inputs) (macs : a.macs = b.macs) :
    (a.permutations = b.permutations →
      observe handle L p (execute ⟨p,ctx,a,tests⟩) = observe handle L p (execute ⟨p,ctx,b,tests⟩)) ∧
    (∀ keys, uniformEquivalent (sampled handle L p ctx tests a (keys := keys))
      (sampled handle L p ctx tests b)) := by
  refine ⟨fun perms => observer_noninterference _ _ _ _ _ _ _ _ _ checked left right same perms macs,?_⟩
  intro keys
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_⟩
  intro d
  exact observer_noninterference handle L p ctx tests
    {a with permutations := permutationsFor d} {b with permutations := permutationsFor d}
    x y checked left right same rfl macs

private theorem stage_get {bags : Array Rows} {i : Nat} {ss : List Sink} {l d : Label} {xs : List Intent}
    (hok : stage bags i ss l = .ok (xs,d)) :
    ∀ k s x, ss[k]? = some s → xs[k]? = some x →
      ∃ rows, bags[s.plan]? = some rows ∧ makeIntent (i + k) s rows = .ok x := by
  induction ss generalizing i l xs with
  | nil => intro k _ _ hs; simp at hs
  | cons s ss ih =>
    unfold stage at hok
    cases hget : bags[s.plan]? with
    | none => rw [hget] at hok; cases hok
    | some rows =>
      rw [hget] at hok; dsimp only at hok
      cases hm : makeIntent i s rows with
      | error e => rw [hm] at hok; cases hok
      | ok head =>
        rw [hm] at hok; dsimp only at hok
        split at hok
        · cases hok
        · rename_i ys rest hrest
          cases hok
          intro k s' x hs hx
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero] at hs hx
            injection hs with hs; injection hx with hx; subst hs; subst hx
            exact ⟨rows,hget,by simpa using hm⟩
          | succ k =>
            simp only [List.getElem?_cons_succ] at hs hx
            obtain ⟨r',hr',hm'⟩ := ih hrest k s' x hs hx
            rw [show i + 1 + k = i + (k + 1) by omega] at hm'
            exact ⟨r',hr',hm'⟩

private theorem sink_plan_ty {p : Program} {ctx : Context} {s : Sink}
    (hchk : check p (some ctx) = .ok ()) (hmem : s ∈ p.sinks) :
    ∃ q, p.plans[s.plan]? = some q ∧ q.ty = s.ty.input := by
  have hv := (checked_sink hchk s hmem).1
  unfold verifySink at hv
  cases hreq : require (identifier s.name && p.plans[s.plan]?.map Plan.ty == some s.ty.input &&
      subsetNames s.ty.allows p.tags) with
  | error e => simp [hreq,Bind.bind,Except.bind] at hv
  | ok _ =>
    unfold require at hreq
    split at hreq
    · rename_i hcond
      simp only [Bool.and_eq_true,beq_iff_eq] at hcond
      cases hq : p.plans[s.plan]? with
      | none => rw [hq] at hcond; simp at hcond
      | some q => rw [hq] at hcond; simp at hcond; exact ⟨q,rfl,hcond.1.2⟩
    · cases hreq

theorem intents_low_of_bags {handle : Payload → String} {L : TagSet} {p : Program}
    {ctx : Context} {tests : List Environment} {a b : Environment} {x y : List SourceResult}
    (hchk : check p (some ctx) = .ok ())
    (hl : prepareSources p a = some x) (hr : prepareSources p b = some y)
    (hbags : ∀ (i : Nat) (q : Plan) (row₁ row₂ : Rows), p.plans[i]? = some q →
      (evaluatedPrefix ⟨p,ctx,a,tests⟩ x).bags[i]? = some row₁ →
      (evaluatedPrefix ⟨p,ctx,b,tests⟩ y).bags[i]? = some row₂ →
      lowTable L q.ty row₁ row₂)
    {os₁ os₂ : List (Nat × Rows)}
    {is₁ is₂ : List Intent} {ts₁ ts₂ : List Bool}
    (hres₁ : (execute ⟨p,ctx,a,tests⟩).result = .ok os₁ is₁ ts₁)
    (hres₂ : (execute ⟨p,ctx,b,tests⟩).result = .ok os₂ is₂ ts₂) :
    ∀ (k : Nat) (s : Sink) (i₁ i₂ : Intent), p.sinks[k]? = some s → is₁[k]? = some i₁ → is₂[k]? = some i₂ →
      lowTable L s.ty.input i₁.rows i₂.rows ∧
      observeBag handle L s.ty.input i₁.rows = observeBag handle L s.ty.input i₂.rows := by
  have extract : ∀ (env : Environment) (srcs : List SourceResult)
      (os : List (Nat × Rows)) (is : List Intent) (ts : List Bool),
      prepareSources p env = some srcs →
      (execute ⟨p,ctx,env,tests⟩).result = .ok os is ts →
      ∃ l d, stage (evaluatedPrefix ⟨p,ctx,env,tests⟩ srcs).bags 0 p.sinks l = .ok (is,d) := by
    intro env srcs os is ts hprep hres
    unfold execute at hres
    rw [hchk] at hres; dsimp only at hres
    split at hres
    · cases hres
    · rw [hprep] at hres; dsimp only at hres
      unfold finish materialize at hres
      cases hst : (evaluatedPrefix ⟨p,ctx,env,tests⟩ srcs).status with
      | error e => simp only [hst,Except.map] at hres; cases hres
      | ok l =>
        simp only [hst,Except.map] at hres
        split at hres
        · cases hres
        · rename_i is' d' hstg
          split at hres
          · cases hres
          · injection hres with _ his _
            subst his; exact ⟨l,d',hstg⟩
  obtain ⟨l₁,d₁,hst₁⟩ := extract a x os₁ is₁ ts₁ hl hres₁
  obtain ⟨l₂,d₂,hst₂⟩ := extract b y os₂ is₂ ts₂ hr hres₂
  have htyp₁ := live_prefix_schema ⟨p,ctx,a,tests⟩ x hchk hl
  have htyp₂ := live_prefix_schema ⟨p,ctx,b,tests⟩ y hchk hr
  intro k s i₁ i₂ hs hi₁ hi₂
  obtain ⟨r₁,hb₁,hm₁⟩ := stage_get hst₁ k s i₁ hs hi₁
  obtain ⟨r₂,hb₂,hm₂⟩ := stage_get hst₂ k s i₂ hs hi₂
  obtain ⟨q,hq,hqty⟩ := sink_plan_ty hchk (List.mem_of_getElem? hs)
  have hlow_r : lowTable L s.ty.input r₁ r₂ := by
    rw [← hqty]; exact hbags s.plan q r₁ r₂ hq hb₁ hb₂
  have ht₁ : typedBag s.ty.input r₁ := by rw [← hqty]; exact typed_lookup htyp₁ hq hb₁
  have ht₂ : typedBag s.ty.input r₂ := by rw [← hqty]; exact typed_lookup htyp₂ hq hb₂
  have hlow_i := makeIntent_low ht₁ ht₂ hlow_r hm₁ hm₂
  exact ⟨hlow_i,observeBag_respects_low handle L s.ty.input i₁.rows i₂.rows hlow_i⟩

theorem fixed_prefix_low {handle : Payload → String} {L : TagSet} {p : Program}
    {ctx : Context} {tests : List Environment} {a b : Environment} {x y : List SourceResult}
    (hchk : check p (some ctx) = .ok ())
    (hl : prepareSources p a = some x) (hr : prepareSources p b = some y)
    (htests : tests.length = p.tests.length)
    (hsame : lowInputs L p.sources a.inputs b.inputs)
    (hperms : a.permutations = b.permutations) (hmacs : a.macs = b.macs)
    (hnoshuf : noShuffleOrderClear L p)
    (hrel : releaseTrace L ⟨p,ctx,a,tests⟩ = releaseTrace L ⟨p,ctx,b,tests⟩) :
    ∀ (i : Nat) (q : Plan) (row₁ row₂ : Rows), p.plans[i]? = some q →
      (evaluatedPrefix ⟨p,ctx,a,tests⟩ x).bags[i]? = some row₁ →
      (evaluatedPrefix ⟨p,ctx,b,tests⟩ y).bags[i]? = some row₂ →
      lowTable L q.ty row₁ row₂ ∧
      observeBag handle L q.ty row₁ = observeBag handle L q.ty row₂ := by
  let r₁ : Request := ⟨p,ctx,a,tests⟩
  let r₂ : Request := ⟨p,ctx,b,tests⟩
  have haux : ∀ (i : Nat) (q : Plan) (row₁ row₂ : Rows), p.plans[i]? = some q →
      (evaluatedPrefix r₁ x).bags[i]? = some row₁ →
      (evaluatedPrefix r₂ y).bags[i]? = some row₂ →
      lowTable L q.ty row₁ row₂ := by
    cases hg₁ : gather p.sources x bottom with
    | error e =>
      intro i q row₁ _ _ hb₁
      unfold evaluatedPrefix at hb₁; rw [hg₁] at hb₁; simp at hb₁
    | ok pair₁ =>
      cases hg₂ : gather p.sources y bottom with
      | error e =>
        intro i q _ row₂ _ _ hb₂
        unfold evaluatedPrefix at hb₂; rw [hg₂] at hb₂; simp at hb₂
      | ok pair₂ =>
        rcases pair₁ with ⟨ins₁,o₁⟩
        rcases pair₂ with ⟨ins₂,o₂⟩
        have hchks : ∀ k s', p.sources[k]? = some s' → checkSource p (0 + k) s' (some ctx) = .ok () := fun k s' hk => by
          simpa using (graph_checked hchk).1 (s',k) (List.mem_zipIdx_iff_getElem?.mpr hk)
        have hins_low : ∀ (j : Nat) (s : Source) (p₁ p₂ : Rows × Rows), p.sources[j]? = some s →
            ins₁.toArray[j]? = some p₁ → ins₂.toArray[j]? = some p₂ →
            lowTable L s.ty.accepted p₁.1 p₂.1 ∧
            (∀ badTy, s.ty.quarantine = some badTy → lowTable L badTy p₁.2 p₂.2) := by
          intro j s p₁ p₂ hs hp₁ hp₂
          simp only [List.getElem?_toArray] at hp₁ hp₂
          exact gather_low hchks hsame hl hr hg₁ hg₂ j s p₁ p₂ hs hp₁ hp₂
        have htyp₁ := live_prefix_schema r₁ x hchk hl
        have htyp₂ := live_prefix_schema r₂ y hchk hr
        have hstrong : ∀ (n : Nat) (i : Nat), i < n →
            ∀ q row₁ row₂, p.plans[i]? = some q →
              (evaluatedPrefix r₁ x).bags[i]? = some row₁ →
              (evaluatedPrefix r₂ y).bags[i]? = some row₂ →
              lowTable L q.ty row₁ row₂ := by
          intro n
          induction n with
          | zero => intro i hi; omega
          | succ n ih =>
            intro i hi q row₁ row₂ hq hb₁ hb₂
            by_cases hlt : i < n
            · exact ih i hlt q row₁ row₂ hq hb₁ hb₂
            · have heqi : i = n := by omega
              subst heqi
              have hb₁' : (runPlans r₁ ins₁.toArray p.plans #[] o₁).bags[i]? = some row₁ := by
                unfold evaluatedPrefix at hb₁; rw [hg₁] at hb₁; exact hb₁
              have hb₂' : (runPlans r₂ ins₂.toArray p.plans #[] o₂).bags[i]? = some row₂ := by
                unfold evaluatedPrefix at hb₂; rw [hg₂] at hb₂; exact hb₂
              obtain ⟨pre₁,hsz₁,hpre₁,hev₁⟩ := runPlans_step_eq r₁ ins₁.toArray 0 p.plans #[] o₁ rfl
                (fun m => by simp [r₁]) i q row₁ (Nat.zero_le i) (by simpa [r₁] using hq) hb₁'
              obtain ⟨pre₂,hsz₂,hpre₂,hev₂⟩ := runPlans_step_eq r₂ ins₂.toArray 0 p.plans #[] o₂ rfl
                (fun m => by simp [r₂]) i q row₂ (Nat.zero_le i) (by simpa [r₂] using hq) hb₂'
              have hprior_low : ∀ (j : Nat) (prev : Plan) (r1 r2 : Rows), j < i → p.plans[j]? = some prev →
                  pre₁[j]? = some r1 → pre₂[j]? = some r2 → lowTable L prev.ty r1 r2 := by
                intro j prev r1 r2 hj hpj hp1 hp2
                have h1 : (evaluatedPrefix r₁ x).bags[j]? = some r1 := by
                  unfold evaluatedPrefix; rw [hg₁]; dsimp only; rw [← hpre₁ j hj]; exact hp1
                have h2 : (evaluatedPrefix r₂ y).bags[j]? = some r2 := by
                  unfold evaluatedPrefix; rw [hg₂]; dsimp only; rw [← hpre₂ j hj]; exact hp2
                exact ih j hj prev r1 r2 hpj h1 h2
              have hpre_t₁ : typedBags p pre₁ := by
                intro j r1 hj1
                have hjlt : j < i := by have := (Array.getElem?_eq_some_iff.mp hj1).1; omega
                have h1 : (evaluatedPrefix r₁ x).bags[j]? = some r1 := by
                  unfold evaluatedPrefix; rw [hg₁]; dsimp only; rw [← hpre₁ j hjlt]; exact hj1
                exact htyp₁ j r1 h1
              have hpre_t₂ : typedBags p pre₂ := by
                intro j r2 hj2
                have hjlt : j < i := by have := (Array.getElem?_eq_some_iff.mp hj2).1; omega
                have h2 : (evaluatedPrefix r₂ y).bags[j]? = some r2 := by
                  unfold evaluatedPrefix; rw [hg₂]; dsimp only; rw [← hpre₂ j hjlt]; exact hj2
                exact htyp₂ j r2 h2
              have hinf : inferPlan p i q.op (some ctx) = .ok q.ty :=
                (graph_checked hchk).2 (q,i) (List.mem_zipIdx_iff_getElem?.mpr hq)
              have hrel_step : ∀ before, baselineReleaseType p i q.op ctx = some before →
                  newlyVisible L before q.ty = true →
                  disclosure L q.ty row₁ = disclosure L q.ty row₂ := by
                intro before hbase hnew
                obtain ⟨raw,hraw,hfl,hm,_,_,_⟩ := inferPlan_raw_fields hinf
                have hrelty : releaseType p i q.op (some ctx) = .ok raw := by
                  unfold baselineReleaseType at hbase
                  cases hop : q.op <;> simp [hop,releasePoint] at hbase
                  all_goals unfold inferRaw at hraw; rw [hop] at hraw; exact hraw
                obtain ⟨before',hbase',happ_imp⟩ := release_baseline_facts hrelty
                rw [hbase] at hbase'; injection hbase' with hbe; subst hbe
                have hnew_raw : newlyVisible L before raw = true := by
                  unfold newlyVisible at hnew ⊢
                  rw [← hm,← hfl]; exact hnew
                have happ : ctx.approvals.any (·.1 == i) = true := happ_imp L hnew_raw
                have hm₁ := (releaseTrace_mem_unique (r := r₁) hchk hl htests happ hq hbase hnew hb₁).1
                rw [hrel] at hm₁
                exact (releaseTrace_mem_unique (r := r₂) hchk hr htests happ hq hbase hnew hb₂).2 _ hm₁
              have hshuf_step : ∀ j prev, q.op = .shuffle j → p.plans[j]? = some prev →
                  q.ty.membership.within L = true → q.ty.order.within L = true →
                  row₁.map (visibleRow L q.ty) = row₂.map (visibleRow L q.ty) := by
                intro j prev hop hpj hqm hqo
                have hpo : prev.ty.order.within L = true := hnoshuf i j q prev hq hop hpj hqm hqo
                obtain ⟨raw,hraw,hfl,hm,_,_,_⟩ := inferPlan_raw_fields hinf
                unfold inferRaw at hraw; rw [hop] at hraw
                obtain ⟨before,hbase,_⟩ := release_baseline_facts hraw
                unfold baselineReleaseType at hbase
                simp only [releasePoint] at hbase
                have hjlt : j < i := by
                  cases htk : (p.plans.take i)[j]? with
                  | none => rw [htk] at hbase; cases hbase
                  | some pr =>
                    have := (List.getElem?_eq_some_iff.mp htk).1
                    simp at this; omega
                have htk : (p.plans.take i)[j]? = some prev := by
                  rw [List.getElem?_take_of_lt hjlt,hpj]
                rw [htk] at hbase; injection hbase with hbe; subst hbe
                have hraw_fs : raw.fields = prev.ty.fields ∧ raw.membership = prev.ty.membership := by
                  unfold releaseType at hraw
                  simp only [releasePoint,htk,Option.getD_some] at hraw
                  obtain ⟨tags,_,hraw⟩ := ok_bind hraw
                  unfold authorize at hraw; split at hraw <;> try cases hraw
                  exact ⟨rfl,rfl⟩
                have hfs_eq : q.ty.fields = prev.ty.fields := hfl.trans hraw_fs.1
                have hmem_eq : q.ty.membership = prev.ty.membership := hm.trans hraw_fs.2
                unfold evalPlan at hev₁ hev₂; rw [hop] at hev₁ hev₂; dsimp only at hev₁ hev₂
                obtain ⟨ra,hra,hev₁⟩ := eval_bags_lookup hev₁
                obtain ⟨rb,hrb,hev₂⟩ := eval_bags_lookup hev₂
                have hlow_prev := hprior_low j prev ra rb hjlt hpj hra hrb (by rwa [← hmem_eq])
                simp only [hpo,↓reduceIte] at hlow_prev
                have hlen : ra.length = rb.length := by have := congrArg List.length hlow_prev; simpa using this
                dsimp only [r₁,r₂] at hev₁ hev₂
                rw [hperms] at hev₁
                unfold shuffleRows at hev₁ hev₂
                rw [hlen] at hev₁
                cases hf : b.permutations.filter (fun (k,n,_) => k == i && n == rb.length) with
                | nil => rw [hf] at hev₁; cases hev₁
                | cons hd tl =>
                  rw [hf] at hev₁ hev₂
                  cases tl with
                  | cons _ _ => cases hev₁
                  | nil =>
                    dsimp only at hev₁ hev₂
                    split at hev₁
                    · rename_i hperm_ok
                      simp only [hperm_ok,↓reduceIte] at hev₂
                      injection hev₁ with e₁; injection hev₂ with e₂; subst e₁; subst e₂
                      have hcongr : visibleRow L q.ty = visibleRow L prev.ty := by
                        funext r; unfold visibleRow; rw [hfs_eq]
                      rw [hcongr]
                      exact drawRows_eq_of_visible hlow_prev hd.2.2
                    · cases hev₁
              exact evalPlan_conf_step hchk hq hpre_t₁ hpre_t₂ hins_low hprior_low
                hmacs hev₁ hev₂ hrel_step hshuf_step
        intro i q row₁ row₂ hq hb₁ hb₂
        exact hstrong p.plans.length i (List.getElem?_eq_some_iff.mp hq).1 q row₁ row₂ hq hb₁ hb₂
  intro i q row₁ row₂ hq hb₁ hb₂
  have hlow := haux i q row₁ row₂ hq hb₁ hb₂
  exact ⟨hlow,observeBag_respects_low handle L q.ty row₁ row₂ hlow⟩

def jointView (handle L r) :=
  (observe handle L r.program (execute r),releaseViews handle L r)

theorem confidentiality (handle : Payload → String) (L : TagSet) (p : Program)
    (ctx : Context) (tests : List Environment) (a b : Environment) (x y : List SourceResult)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p a = some x) (right : prepareSources p b = some y)
    (same : lowInputs L p.sources a.inputs b.inputs) (macs : a.macs = b.macs) :
    (a.permutations = b.permutations →
      tests.length = p.tests.length →
      noShuffleOrderClear L p →
      releaseTrace L ⟨p,ctx,a,tests⟩ = releaseTrace L ⟨p,ctx,b,tests⟩ →
      jointView handle L ⟨p,ctx,a,tests⟩ = jointView handle L ⟨p,ctx,b,tests⟩ ∧
      (∀ (i : Nat) (q : Plan) (row₁ row₂ : Rows), p.plans[i]? = some q →
        (evaluatedPrefix ⟨p,ctx,a,tests⟩ x).bags[i]? = some row₁ →
        (evaluatedPrefix ⟨p,ctx,b,tests⟩ y).bags[i]? = some row₂ →
        lowTable L q.ty row₁ row₂ ∧
        observeBag handle L q.ty row₁ = observeBag handle L q.ty row₂) ∧
      (∀ os₁ os₂ is₁ is₂ ts₁ ts₂,
        (execute ⟨p,ctx,a,tests⟩).result = .ok os₁ is₁ ts₁ →
        (execute ⟨p,ctx,b,tests⟩).result = .ok os₂ is₂ ts₂ →
        ∀ (k : Nat) (s : Sink) (i₁ i₂ : Intent), p.sinks[k]? = some s → is₁[k]? = some i₁ → is₂[k]? = some i₂ →
          lowTable L s.ty.input i₁.rows i₂.rows ∧
          observeBag handle L s.ty.input i₁.rows = observeBag handle L s.ty.input i₂.rows)) ∧
    (∀ keys, keys.Nodup → noNewlyVisibleRelease L p ctx →
      ∃ F G : Schedule keys → Schedule keys,
        (∀ d, G (F d) = d) ∧ (∀ d, F (G d) = d) ∧
        ∀ d,
          (∀ (i : Nat) (q : Plan) (row₁ row₂ : Rows), p.plans[i]? = some q →
            (evaluatedPrefix ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩ x).bags[i]? = some row₁ →
            (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor (F d)},tests⟩ y).bags[i]? = some row₂ →
            lowTable L q.ty row₁ row₂ ∧
            observeBag handle L q.ty row₁ = observeBag handle L q.ty row₂) ∧
          (∀ os₁ os₂ is₁ is₂ ts₁ ts₂,
            (execute ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩).result = .ok os₁ is₁ ts₁ →
            (execute ⟨p,ctx,{b with permutations := permutationsFor (F d)},tests⟩).result = .ok os₂ is₂ ts₂ →
            ∀ (k : Nat) (s : Sink) (i₁ i₂ : Intent), p.sinks[k]? = some s → is₁[k]? = some i₁ → is₂[k]? = some i₂ →
              lowTable L s.ty.input i₁.rows i₂.rows ∧
              observeBag handle L s.ty.input i₁.rows = observeBag handle L s.ty.input i₂.rows)) ∧
    (∀ keys, uniformEquivalent (sampled handle L p ctx tests a (keys := keys))
      (sampled handle L p ctx tests b)) ∧
    (∀ keys, uniformEquivalent
        (fun d : Schedule keys => releaseTrace L ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩)
        (fun d : Schedule keys => releaseTrace L ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩) →
      uniformEquivalent
        (fun d : Schedule keys => jointView handle L ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩)
        (fun d : Schedule keys => jointView handle L ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩)) := by
  obtain ⟨fixed,uniform⟩ := transcript_independence handle L p ctx tests a b x y checked left right same macs
  refine ⟨?_,?_,uniform,?_⟩
  · intro perms htests hnoshuf released
    have hbags := fixed_prefix_low (handle := handle) checked left right htests same perms macs hnoshuf released
    refine ⟨?_,hbags,?_⟩
    · unfold jointView
      rw [fixed perms,release_rendering,release_rendering,released]
    · intro os₁ os₂ is₁ is₂ ts₁ ts₂ hr₁ hr₂
      exact intents_low_of_bags checked left right
        (fun i q r₁ r₂ hq hb₁ hb₂ => (hbags i q r₁ r₂ hq hb₁ hb₂).1) hr₁ hr₂
  · intro keys hnodup hnonew
    cases hg₁ : gather p.sources x bottom with
    | error e =>
      refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun d => ⟨?_,?_⟩⟩
      · intro i q r₁ _ _ hb₁
        unfold evaluatedPrefix at hb₁; rw [hg₁] at hb₁; simp at hb₁
      · intro os₁ _ is₁ _ ts₁ _ hr₁ _
        exfalso
        have hl' : prepareSources p {a with permutations := permutationsFor d} = some x := left
        unfold execute at hr₁; rw [checked] at hr₁; dsimp only at hr₁
        split at hr₁
        · cases hr₁
        · rw [hl'] at hr₁; dsimp only at hr₁
          unfold finish materialize evaluatedPrefix at hr₁
          rw [hg₁] at hr₁; cases hr₁
    | ok pair₁ =>
      cases hg₂ : gather p.sources y bottom with
      | error e =>
        refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun d => ⟨?_,?_⟩⟩
        · intro i q _ r₂ _ _ hb₂
          unfold evaluatedPrefix at hb₂; rw [hg₂] at hb₂; simp at hb₂
        · intro _ os₂ _ is₂ _ ts₂ _ hr₂
          exfalso
          have hr' : prepareSources p {b with permutations := permutationsFor (id d)} = some y := right
          unfold execute at hr₂; rw [checked] at hr₂; dsimp only at hr₂
          split at hr₂
          · cases hr₂
          · rw [hr'] at hr₂; dsimp only at hr₂
            unfold finish materialize evaluatedPrefix at hr₂
            rw [hg₂] at hr₂; cases hr₂
      | ok pair₂ =>
        rcases pair₁ with ⟨ins₁,o₁⟩
        rcases pair₂ with ⟨ins₂,o₂⟩
        obtain ⟨F,G,hGF,hFG,hlow⟩ := shuffle_schedule_coupling (tests := tests)
          checked left right same macs hnodup hnonew ins₁ ins₂ o₁ o₂ hg₁ hg₂
        refine ⟨F,G,hGF,hFG,fun d => ⟨?_,?_⟩⟩
        · intro i q r₁ r₂ hq hb₁ hb₂
          have hl := hlow d i q r₁ r₂ hq hb₁ hb₂
          exact ⟨hl,observeBag_respects_low handle L q.ty r₁ r₂ hl⟩
        · intro os₁ os₂ is₁ is₂ ts₁ ts₂ hr₁ hr₂
          exact intents_low_of_bags
            (a := {a with permutations := permutationsFor d})
            (b := {b with permutations := permutationsFor (F d)})
            checked left right (hlow d) hr₁ hr₂
  · intro keys released
    cases visible : (jobOutcome p).within L with
    | false =>
      obtain ⟨f,g,inv,rev,paired⟩ := released
      refine ⟨f,g,inv,rev,fun d => ?_⟩
      have obs := protected_transcript handle L p
        (execute ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩)
        (execute ⟨p,ctx,{b with permutations := permutationsFor (f d)},tests⟩) visible
      have eq := paired d
      dsimp only [jointView] at eq ⊢
      rw [obs,release_rendering,release_rendering,eq]
    | true =>
      have eq := public_preparation _ _ _ _ _ _ _ (job_sources checked visible) same left right
      subst y
      refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun d => ?_⟩
      let a' := {a with permutations := permutationsFor d}
      let b' := {b with permutations := permutationsFor d}
      have obs := observer_noninterference handle L p ctx tests a' b' x x checked left right same rfl macs
      have trace := same_releases L p ctx tests a' b' x left right (same_prefix _ _ _ _ _ _ rfl macs)
      change jointView handle L ⟨p,ctx,a',tests⟩ = jointView handle L ⟨p,ctx,b',tests⟩
      unfold jointView
      rw [obs,release_rendering,release_rendering,trace]

private theorem stage_length {bags : Array Rows} {i : Nat} {ss : List Sink} {l d : Label} {xs : List Intent}
    (hok : stage bags i ss l = .ok (xs,d)) : xs.length = ss.length := by
  induction ss generalizing i l xs with
  | nil => simp [stage] at hok; cases hok.1; rfl
  | cons s ss ih =>
    unfold stage at hok
    cases hget : bags[s.plan]? with
    | none => rw [hget] at hok; cases hok
    | some rows =>
      rw [hget] at hok; dsimp only at hok
      cases hm : makeIntent i s rows with
      | error e => rw [hm] at hok; cases hok
      | ok head =>
        rw [hm] at hok; dsimp only at hok
        split at hok
        · cases hok
        · rename_i ys rest hrest
          cases hok
          simp [ih hrest]

private theorem filterMap_eq_of_map_eq {α β : Type} (f : α → Option β) {xs ys : List α}
    (h : xs.map f = ys.map f) : xs.filterMap f = ys.filterMap f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [List.filterMap_cons,h.1,ih h.2]

theorem released_observer_noninterference (handle : Payload → String) (L : TagSet) (p : Program)
    (ctx : Context) (tests : List Environment) (a b : Environment) (x y : List SourceResult)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p a = some x) (right : prepareSources p b = some y)
    (htests : tests.length = p.tests.length)
    (same : lowInputs L p.sources a.inputs b.inputs)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs)
    (hnoshuf : noShuffleOrderClear L p)
    (hrel : releaseTrace L ⟨p,ctx,a,tests⟩ = releaseTrace L ⟨p,ctx,b,tests⟩)
    {os₁ os₂ : List (Nat × Rows)} {is₁ is₂ : List Intent} {ts₁ ts₂ : List Bool}
    (hres₁ : (execute ⟨p,ctx,a,tests⟩).result = .ok os₁ is₁ ts₁)
    (hres₂ : (execute ⟨p,ctx,b,tests⟩).result = .ok os₂ is₂ ts₂) :
    observeReleased handle L p (some ctx) (execute ⟨p,ctx,a,tests⟩) =
      observeReleased handle L p (some ctx) (execute ⟨p,ctx,b,tests⟩) := by
  unfold observeReleased releasedTranscript
  cases hjob : (jobOutcome p).within L with
  | true =>
    simp only [↓reduceIte]
    exact observer_noninterference handle L p ctx tests a b x y checked left right same perms macs
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [hres₁,hres₂]
    cases hgate : (!ctx.exportEnabled || !hasVisibleSinkOutcome p (some ctx) L) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      have extract : ∀ (env : Environment) (srcs : List SourceResult)
          (os : List (Nat × Rows)) (is : List Intent) (ts : List Bool),
          prepareSources p env = some srcs →
          (execute ⟨p,ctx,env,tests⟩).result = .ok os is ts →
          (∃ l d, stage (evaluatedPrefix ⟨p,ctx,env,tests⟩ srcs).bags 0 p.sinks l = .ok (is,d)) ∧
            ts = p.tests.map (fun _ => true) := by
        intro env srcs os is ts hprep hres
        unfold execute at hres
        rw [checked] at hres; dsimp only at hres
        split at hres
        · cases hres
        · rw [hprep] at hres; dsimp only at hres
          unfold finish materialize at hres
          cases hst : (evaluatedPrefix ⟨p,ctx,env,tests⟩ srcs).status with
          | error e => simp only [hst,Except.map] at hres; cases hres
          | ok l =>
            simp only [hst,Except.map] at hres
            split at hres
            · cases hres
            · rename_i is' d' hstg
              split at hres
              · cases hres
              · injection hres with _ his hts
                subst his; subst hts; exact ⟨⟨l,d',hstg⟩,rfl⟩
      obtain ⟨⟨l₁,d₁,hst₁⟩,hts₁⟩ := extract a x os₁ is₁ ts₁ left hres₁
      obtain ⟨⟨l₂,d₂,hst₂⟩,hts₂⟩ := extract b y os₂ is₂ ts₂ right hres₂
      have hlen₁ : is₁.length = p.sinks.length := stage_length hst₁
      have hlen₂ : is₂.length = p.sinks.length := stage_length hst₂
      have hbags := fixed_prefix_low (handle := handle) checked left right htests same perms macs hnoshuf hrel
      have hintents := intents_low_of_bags (handle := handle) checked left right
        (fun i q r₁ r₂ hq hb₁ hb₂ => (hbags i q r₁ r₂ hq hb₁ hb₂).1) hres₁ hres₂
      have hmap : is₁.map (observeReleasedIntent handle L p (some ctx)) =
          is₂.map (observeReleasedIntent handle L p (some ctx)) := by
        apply List.ext_getElem (by simp [hlen₁,hlen₂])
        intro k hk₁ hk₂
        have hks : k < p.sinks.length := by simpa [hlen₁] using hk₁
        have hs : p.sinks[k]? = some (p.sinks[k]'hks) := List.getElem?_eq_getElem hks
        have hi₁ : is₁[k]? = some (is₁[k]'(by simpa using hk₁)) := List.getElem?_eq_getElem (by simpa using hk₁)
        have hi₂ : is₂[k]? = some (is₂[k]'(by simpa using hk₂)) := List.getElem?_eq_getElem (by simpa using hk₂)
        obtain ⟨r₁,_,hm₁⟩ := stage_get hst₁ k _ _ hs hi₁
        obtain ⟨r₂,_,hm₂⟩ := stage_get hst₂ k _ _ hs hi₂
        have hidx₁ : (is₁[k]'(by simpa using hk₁)).sink = k := by simpa using intent_index hm₁
        have hidx₂ : (is₂[k]'(by simpa using hk₂)).sink = k := by simpa using intent_index hm₂
        have hob := (hintents k _ _ _ hs hi₁ hi₂).2
        simp only [List.getElem_map,observeReleasedIntent,hidx₁,hidx₂,hs,Option.bind_some,hob]
      rw [filterMap_eq_of_map_eq _ hmap,hts₁,hts₂]

private theorem runPlans_ok_size (r : Request) (inputs : Array (Rows × Rows))
    (ps : List Plan) (bags : Array Rows) (l l' : Label)
    (h : (runPlans r inputs ps bags l).status = .ok l') :
    (runPlans r inputs ps bags l).bags.size = bags.size + ps.length := by
  induction ps generalizing bags l with
  | nil => simp [runPlans]
  | cons q qs ih =>
    unfold runPlans at h ⊢
    cases hev : evalPlan r.program bags.size q inputs bags r.live.permutations r.live.macs with
    | error e => rw [hev] at h; dsimp only at h; cases h
    | ok rows =>
      rw [hev] at h; dsimp only at h ⊢
      have := ih (bags.push rows) (l.join q.ty.outcome) h
      simp at this ⊢; omega

theorem coupled_released_observer_noninterference (handle : Payload → String) (L : TagSet)
    (p : Program) (ctx : Context) (tests : List Environment) (a b : Environment)
    (x y : List SourceResult) (keys : List DrawKey)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p a = some x) (right : prepareSources p b = some y)
    (htests : tests.length = p.tests.length)
    (same : lowInputs L p.sources a.inputs b.inputs)
    (macs : a.macs = b.macs)
    (hnodup : keys.Nodup)
    (hnoshuf : noShuffleInReleaseAncestors L p ctx)
    (hrel : ∀ d : Schedule keys,
      releaseTrace L ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩ =
        releaseTrace L ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩)
    (hokA : ∀ d : Schedule keys, ∃ os is ts,
      (execute ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩).result = .ok os is ts)
    (hokB : ∀ d : Schedule keys, ∃ os is ts,
      (execute ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩).result = .ok os is ts) :
    uniformEquivalent
      (fun d : Schedule keys =>
        observeReleased handle L p (some ctx)
          (execute ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩))
      (fun d : Schedule keys =>
        observeReleased handle L p (some ctx)
          (execute ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩)) := by
  cases hjob : (jobOutcome p).within L with
  | true =>
    refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun d => ?_⟩
    unfold observeReleased releasedTranscript
    simp only [hjob,↓reduceIte]
    exact observer_noninterference handle L p ctx tests
      {a with permutations := permutationsFor d} {b with permutations := permutationsFor d}
      x y checked left right same rfl macs
  | false =>
    have extract : ∀ (env : Environment) (srcs : List SourceResult)
        (os : List (Nat × Rows)) (is : List Intent) (ts : List Bool),
        prepareSources p env = some srcs →
        (execute ⟨p,ctx,env,tests⟩).result = .ok os is ts →
        (∃ l, (evaluatedPrefix ⟨p,ctx,env,tests⟩ srcs).status = .ok l ∧
          ∃ d, stage (evaluatedPrefix ⟨p,ctx,env,tests⟩ srcs).bags 0 p.sinks l = .ok (is,d)) ∧
          ts = p.tests.map (fun _ => true) := by
      intro env srcs os is ts hprep hres
      unfold execute at hres
      rw [checked] at hres; dsimp only at hres
      split at hres
      · cases hres
      · rw [hprep] at hres; dsimp only at hres
        unfold finish materialize at hres
        cases hst : (evaluatedPrefix ⟨p,ctx,env,tests⟩ srcs).status with
        | error e => simp only [hst,Except.map] at hres; cases hres
        | ok l =>
          simp only [hst,Except.map] at hres
          split at hres
          · cases hres
          · rename_i is' d' hstg
            split at hres
            · cases hres
            · injection hres with _ his hts
              subst his; subst hts; exact ⟨⟨l,rfl,d',hstg⟩,rfl⟩
    cases hg₁ : gather p.sources x bottom with
    | error e =>
      refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun d => ?_⟩
      obtain ⟨os₁,is₁,ts₁,hres₁⟩ := hokA d
      obtain ⟨⟨l,hst,_⟩,_⟩ := extract {a with permutations := permutationsFor d} x os₁ is₁ ts₁ left hres₁
      unfold evaluatedPrefix at hst; rw [hg₁] at hst; cases hst
    | ok pair₁ =>
      cases hg₂ : gather p.sources y bottom with
      | error e =>
        refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun d => ?_⟩
        obtain ⟨os₂,is₂,ts₂,hres₂⟩ := hokB d
        obtain ⟨⟨l,hst,_⟩,_⟩ := extract {b with permutations := permutationsFor d} y os₂ is₂ ts₂ right hres₂
        unfold evaluatedPrefix at hst; rw [hg₂] at hst; cases hst
      | ok pair₂ =>
        rcases pair₁ with ⟨ins₁,o₁⟩
        rcases pair₂ with ⟨ins₂,o₂⟩
        have hsizeB : ∀ d : Schedule keys,
            (evaluatedPrefix ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩ y).bags.size = p.plans.length := by
          intro d
          obtain ⟨os₂,is₂,ts₂,hres₂⟩ := hokB d
          obtain ⟨⟨l,hst,_⟩,_⟩ := extract {b with permutations := permutationsFor d} y os₂ is₂ ts₂ right hres₂
          unfold evaluatedPrefix at hst ⊢; rw [hg₂] at hst ⊢
          have := runPlans_ok_size ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩ ins₂.toArray p.plans #[] o₂ l hst
          simpa using this
        obtain ⟨F,G,hGF,hFG,_,hlow⟩ := shuffle_schedule_coupling_released
          checked left right htests same macs hnodup hnoshuf hrel hsizeB ins₁ ins₂ o₁ o₂ hg₁ hg₂
        refine ⟨F,G,hGF,hFG,fun d => ?_⟩
        obtain ⟨os₁,is₁,ts₁,hres₁⟩ := hokA d
        obtain ⟨os₂,is₂,ts₂,hres₂⟩ := hokB (F d)
        unfold observeReleased releasedTranscript
        simp only [hjob,Bool.false_eq_true,↓reduceIte,hres₁,hres₂]
        cases hgate : (!ctx.exportEnabled || !hasVisibleSinkOutcome p (some ctx) L) with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte]
          obtain ⟨⟨l₁,_,d₁,hst₁⟩,hts₁⟩ := extract {a with permutations := permutationsFor d} x os₁ is₁ ts₁ left hres₁
          obtain ⟨⟨l₂,_,d₂,hst₂⟩,hts₂⟩ := extract {b with permutations := permutationsFor (F d)} y os₂ is₂ ts₂ right hres₂
          have hlen₁ : is₁.length = p.sinks.length := stage_length hst₁
          have hlen₂ : is₂.length = p.sinks.length := stage_length hst₂
          have hintents := intents_low_of_bags (handle := handle)
            (a := {a with permutations := permutationsFor d})
            (b := {b with permutations := permutationsFor (F d)})
            checked left right (hlow d) hres₁ hres₂
          have hmap : is₁.map (observeReleasedIntent handle L p (some ctx)) =
              is₂.map (observeReleasedIntent handle L p (some ctx)) := by
            apply List.ext_getElem (by simp [hlen₁,hlen₂])
            intro k hk₁ hk₂
            have hks : k < p.sinks.length := by simpa [hlen₁] using hk₁
            have hs : p.sinks[k]? = some (p.sinks[k]'hks) := List.getElem?_eq_getElem hks
            have hi₁ : is₁[k]? = some (is₁[k]'(by simpa using hk₁)) := List.getElem?_eq_getElem (by simpa using hk₁)
            have hi₂ : is₂[k]? = some (is₂[k]'(by simpa using hk₂)) := List.getElem?_eq_getElem (by simpa using hk₂)
            obtain ⟨r₁,_,hm₁⟩ := stage_get hst₁ k _ _ hs hi₁
            obtain ⟨r₂,_,hm₂⟩ := stage_get hst₂ k _ _ hs hi₂
            have hidx₁ : (is₁[k]'(by simpa using hk₁)).sink = k := by simpa using intent_index hm₁
            have hidx₂ : (is₂[k]'(by simpa using hk₂)).sink = k := by simpa using intent_index hm₂
            have hob := (hintents k _ _ _ hs hi₁ hi₂).2
            simp only [List.getElem_map,observeReleasedIntent,hidx₁,hidx₂,hs,Option.bind_some,hob]
          rw [filterMap_eq_of_map_eq _ hmap,hts₁,hts₂]

end DanaCore
