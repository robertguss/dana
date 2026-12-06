import DanaCore.ConfStep

namespace DanaCore

theorem inferPlan_raw_fields {p i op ctx t} (h : inferPlan p i op ctx = .ok t) :
    ∃ raw, inferRaw p i op ctx = .ok raw ∧
      t.fields = raw.fields ∧ t.membership = raw.membership ∧ t.order = raw.order ∧ t.outcome = raw.outcome ∧
      t.names.Nodup := by
  unfold inferPlan at h
  obtain ⟨raw,hraw,h⟩ := ok_bind h
  obtain ⟨_,hreq,h⟩ := ok_bind h
  simp only [require,Bool.and_eq_true,decide_eq_true_eq] at hreq
  split at hreq <;> try cases hreq
  rename_i hcond
  cases h
  exact ⟨raw,hraw,rfl,rfl,rfl,rfl,hcond.2⟩

private theorem newlyVisible_self (L : TagSet) (t : TableTy) : newlyVisible L t t = false := by
  unfold newlyVisible
  cases hm : t.membership.within L with
  | false => rfl
  | true =>
    simp only [Bool.not_true,Bool.false_or,Bool.true_and,List.any_eq_false]
    intro pair hp
    have heq : pair.1 = pair.2 := by
      have aux : ∀ (xs : List Field), pair ∈ xs.zip xs → pair.1 = pair.2 := by
        intro xs
        induction xs with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h
          simp only [List.zip_cons_cons,List.mem_cons] at h
          rcases h with rfl|htl
          · rfl
          · exact ih htl
      exact aux t.fields hp
    rw [heq]
    cases pair.2.label.within L <;> simp

theorem newlyVisible_false_fields {L : TagSet} {before after : TableTy}
    (hn : newlyVisible L before after = false) (hm : after.membership.within L = true) :
    before.membership.within L = true ∧
    ∀ pair ∈ before.fields.zip after.fields, pair.2.label.within L = true → pair.1.label.within L = true := by
  unfold newlyVisible at hn
  simp only [hm,Bool.true_and,Bool.or_eq_false_iff,Bool.not_eq_false',List.any_eq_false] at hn
  refine ⟨hn.1,?_⟩
  intro pair hp h2
  have h1 := hn.2 pair hp
  simp only [h2,Bool.and_true] at h1
  cases h : pair.1.label.within L <;> simp [h] at h1 ⊢

private theorem labels_ok_of_same_names {t₁ t₂ : TableTy} {ns : List String} {l : Label}
    (hnames : t₁.fields.map Field.name = t₂.fields.map Field.name)
    (hl : t₁.labels ns = .ok l) : ∃ l', t₂.labels ns = .ok l' := by
  have hmem : ∀ x ∈ ns, ∃ f, t₂.lookup x = .ok f := by
    intro x hx
    obtain ⟨f,hf⟩ := labels_member_found hl x hx
    have hfn : f.name = x := by have := List.find?_some hf; simpa using this
    have hxmem : x ∈ t₂.fields.map Field.name := by
      rw [← hnames]; exact List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some hf,hfn⟩
    obtain ⟨g,hg,hgn⟩ := List.mem_map.mp hxmem
    cases hfd : t₂.fields.find? (·.name == x) with
    | some y => exact ⟨y,by simp [TableTy.lookup,hfd]⟩
    | none => exact absurd (List.find?_eq_none.mp hfd g hg) (by simp [hgn])
  unfold TableTy.labels at hl ⊢
  obtain ⟨_,hnd,_⟩ := ok_bind hl
  rw [hnd]
  have hfold : ∀ (xs : List String) (acc : Label), (∀ x ∈ xs, ∃ f, t₂.lookup x = .ok f) →
      ∃ l', xs.foldlM (fun l n => (fun a => l.join a.label) <$> t₂.lookup n) acc = .ok l' := by
    intro xs
    induction xs with
    | nil => intro acc _; exact ⟨acc,rfl⟩
    | cons x xs ih =>
      intro acc hxs
      obtain ⟨f,hf⟩ := hxs x List.mem_cons_self
      obtain ⟨l',hl'⟩ := ih (acc.join f.label) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      exact ⟨l',by simp only [List.foldlM_cons,hf,Functor.map,Except.map,bind,Except.bind]; exact hl'⟩
  obtain ⟨l',hl'⟩ := hfold ns bottom hmem
  exact ⟨l',by simp only [bind,Except.bind]; exact hl'⟩

theorem release_baseline_facts {p i op ctx raw}
    (hrel : releaseType p i op (some ctx) = .ok raw) :
    ∃ before, baselineReleaseType p i op ctx = some before ∧
      (∀ L, newlyVisible L before raw = true → ctx.approvals.any (·.1 == i) = true) := by
  unfold releaseType at hrel
  cases hrp : releasePoint op with
  | none => rw [hrp] at hrel; cases hrel
  | some pair =>
    rcases pair with ⟨j,reason⟩
    rw [hrp] at hrel; dsimp only at hrel
    cases hq : (p.plans.take i)[j]? with
    | none => rw [hq] at hrel; cases hrel
    | some q =>
      rw [hq] at hrel; simp only [Option.getD_some] at hrel
      obtain ⟨tags,htags,hrel⟩ := ok_bind hrel
      have hno_app : ctx.approvals.any (·.1 == i) = false → tags = [] ∧ (ctx.coarser.lookup i).getD [] = [] := by
        intro hna
        have hnf : ctx.approvals.find? (·.1 == i) = none := by
          cases hf : ctx.approvals.find? (·.1 == i) with
          | none => rfl
          | some x =>
            have hsat : (x.1 == i) = true := List.find?_some (p := fun (y : Nat × String × TagSet) => y.1 == i) hf
            have : ctx.approvals.any (·.1 == i) = true :=
              List.any_eq_true.mpr ⟨x,List.mem_of_find?_eq_some hf,hsat⟩
            rw [hna] at this; cases this
        unfold releaseTags at htags
        rw [hnf] at htags; dsimp only at htags
        split at htags
        · cases htags
        rename_i hco
        have hce : (ctx.coarser.lookup i).getD [] = [] := by
          cases hc : (ctx.coarser.lookup i).getD [] with
          | nil => rfl
          | cons _ _ => simp [hc] at hco
        exact ⟨(Except.ok.inj htags).symm,hce⟩
      have hclear_nil : ∀ l : Label, l.clear [] = l := fun l => by cases l; simp [Label.clear]
      cases op with
      | shuffle j' =>
        simp only [releasePoint,Option.some.injEq,Prod.mk.injEq] at hrp
        obtain ⟨rfl,rfl⟩ := hrp
        refine ⟨q.ty,by simp [baselineReleaseType,releasePoint,hq],?_⟩
        intro L hnew
        cases happ : ctx.approvals.any (·.1 == i) with
        | true => rfl
        | false =>
          obtain ⟨rfl,_⟩ := hno_app happ
          simp only [authorize,subsetNames,List.all_nil,↓reduceIte,hclear_nil] at hrel
          cases hrel
          rw [newlyVisible_self] at hnew; cases hnew
      | declassify j' n r =>
        simp only [releasePoint,Option.some.injEq,Prod.mk.injEq] at hrp
        obtain ⟨rfl,rfl⟩ := hrp
        refine ⟨q.ty,by simp [baselineReleaseType,releasePoint,hq],?_⟩
        intro L hnew
        cases happ : ctx.approvals.any (·.1 == i) with
        | true => rfl
        | false =>
          obtain ⟨rfl,_⟩ := hno_app happ
          simp only [Option.isSome_some,List.isEmpty_nil,Bool.or_true,Bool.and_true,Bool.or_true,↓reduceIte] at hrel
          cases hrel
      | pseudonymize j' n key ver =>
        simp only [releasePoint,Option.some.injEq,Prod.mk.injEq] at hrp
        obtain ⟨rfl,rfl⟩ := hrp
        refine ⟨retain {q.ty with fields := q.ty.fields.map (pseudoField n [])} (q.ty.names.erase n),
          by simp [baselineReleaseType,releasePoint,hq],?_⟩
        intro L hnew
        cases happ : ctx.approvals.any (·.1 == i) with
        | true => rfl
        | false =>
          obtain ⟨rfl,_⟩ := hno_app happ
          obtain ⟨_,h1,hrel⟩ := ok_bind hrel
          split at hrel
          · cases hrel
          obtain ⟨f,hf,hrel⟩ := ok_bind hrel
          obtain ⟨_,h3,hrel⟩ := ok_bind hrel
          simp only [authorize,subsetNames,List.all_nil,↓reduceIte] at hrel
          cases hrel
          rw [newlyVisible_self] at hnew; cases hnew
      | groups j' k person mode =>
        simp only [releasePoint,Option.some.injEq,Prod.mk.injEq] at hrp
        obtain ⟨rfl,rfl⟩ := hrp
        unfold suppressionType at hrel
        cases hsum : q.op with
        | summarize base ns aggs =>
          rw [hsum] at hrel; dsimp only at hrel
          cases hin : p.plans[base]?.map Plan.ty with
          | none => rw [hin] at hrel; cases hrel
          | some input =>
            rw [hin] at hrel; dsimp only at hrel
            obtain ⟨fp,hfp,hrel⟩ := ok_bind hrel
            obtain ⟨u₁,hreq,hrel⟩ := ok_bind hrel
            cases u₁
            obtain ⟨_,hco,hrel⟩ := ok_bind hrel
            have hbase_ok : ∃ before,
                suppressionType p q {ctx with approvals := [], coarser := []} [] [] k person (mode == .drop) none = .ok before := by
              unfold suppressionType
              rw [hsum]; dsimp only
              rw [hin]; dsimp only
              simp only [hfp,hreq,bind,Except.bind,forIn,List.forIn'_nil,pure,Except.pure]
              cases hmd : (mode == .drop) with
              | false => exact ⟨_,by simp [authorize,subsetNames]; rfl⟩
              | true =>
                simp only [hmd,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hrel ⊢
                obtain ⟨lns,hlns,_⟩ := ok_bind hrel
                let d := q.ty.all.join input.all
                let fs1 := (q.ty.fields.map (suppressedField true none aggs ((ctx.coarser.lookup i).getD []) tags d)).map Prod.fst
                let fs0 := (q.ty.fields.map (suppressedField true none aggs [] [] d)).map Prod.fst
                let t1 : TableTy := ⟨fs1,q.ty.membership.join d,q.ty.order.join d,q.ty.grain,q.ty.outcome⟩
                let t0 : TableTy := ⟨fs0,q.ty.membership.join d,q.ty.order.join d,q.ty.grain,q.ty.outcome⟩
                have hnames : t1.fields.map Field.name = t0.fields.map Field.name := by
                  simp only [t1,t0,fs1,fs0,List.map_map]
                  apply List.map_congr_left; intro f _; simp [suppressedField]
                obtain ⟨l0,hl0⟩ := labels_ok_of_same_names hnames hlns
                refine ⟨{t0 with membership := t0.membership.clear []},?_⟩
                change (do
                  let __do_lift ← t0.labels ns
                  if (List.any __do_lift.tags [].contains) = true then authorize [] _ t0
                  else authorize [] _ {t0 with membership := t0.membership.clear []}) = .ok _
                rw [hl0]; simp [bind,Except.bind,authorize,subsetNames]
            obtain ⟨before,hbefore⟩ := hbase_ok
            refine ⟨before,by simp [baselineReleaseType,releasePoint,hq,hbefore,Except.toOption],?_⟩
            intro L hnew
            cases happ : ctx.approvals.any (·.1 == i) with
            | true => rfl
            | false =>
              obtain ⟨rfl,hce⟩ := hno_app happ
              have hrel_orig : suppressionType p q ctx [] [] k person (mode == .drop) none = .ok raw := by
                unfold suppressionType
                rw [hsum]; dsimp only
                rw [hin]; dsimp only
                simp only [hfp,hreq,bind,Except.bind]
                rw [hce] at hco hrel
                simp only [forIn,List.forIn'_nil,pure,Except.pure,bind,Except.bind] at hco ⊢
                exact hrel
              have hsame : suppressionType p q {ctx with approvals := [], coarser := []} [] [] k person (mode == .drop) none =
                  suppressionType p q ctx [] [] k person (mode == .drop) none := rfl
              rw [hsame,hrel_orig] at hbefore
              cases hbefore
              rw [newlyVisible_self] at hnew; cases hnew
        | _ => rw [hsum] at hrel; cases hrel
      | cells j' k person cols =>
        simp only [releasePoint,Option.some.injEq,Prod.mk.injEq] at hrp
        obtain ⟨rfl,rfl⟩ := hrp
        unfold suppressionType at hrel
        cases hsum : q.op with
        | summarize base ns aggs =>
          rw [hsum] at hrel; dsimp only at hrel
          cases hin : p.plans[base]?.map Plan.ty with
          | none => rw [hin] at hrel; cases hrel
          | some input =>
            rw [hin] at hrel; dsimp only at hrel
            obtain ⟨fp,hfp,hrel⟩ := ok_bind hrel
            obtain ⟨u₁,hreq,hrel⟩ := ok_bind hrel
            cases u₁
            obtain ⟨u₂,hcols1,hrel⟩ := ok_bind hrel
            cases u₂
            obtain ⟨u₃,hcols2,hrel⟩ := ok_bind hrel
            cases u₃
            obtain ⟨_,hco,hrel⟩ := ok_bind hrel
            have hbase_ok : ∃ before,
                suppressionType p q {ctx with approvals := [], coarser := []} [] [] k person false (some cols) = .ok before := by
              unfold suppressionType
              rw [hsum]; dsimp only
              rw [hin]; dsimp only
              simp only [hfp,hreq,hcols1,hcols2,bind,Except.bind,forIn,List.forIn'_nil,pure,Except.pure]
              exact ⟨_,by simp [authorize,subsetNames]; rfl⟩
            obtain ⟨before,hbefore⟩ := hbase_ok
            refine ⟨before,by simp [baselineReleaseType,releasePoint,hq,hbefore,Except.toOption],?_⟩
            intro L hnew
            cases happ : ctx.approvals.any (·.1 == i) with
            | true => rfl
            | false =>
              obtain ⟨rfl,hce⟩ := hno_app happ
              have hrel_orig : suppressionType p q ctx [] [] k person false (some cols) = .ok raw := by
                unfold suppressionType
                rw [hsum]; dsimp only
                rw [hin]; dsimp only
                simp only [hfp,hreq,hcols1,hcols2,bind,Except.bind]
                rw [hce] at hrel
                simp only [forIn,List.forIn'_nil,pure,Except.pure]
                exact hrel
              have hsame : suppressionType p q {ctx with approvals := [], coarser := []} [] [] k person false (some cols) =
                  suppressionType p q ctx [] [] k person false (some cols) := rfl
              rw [hsame,hrel_orig] at hbefore
              cases hbefore
              rw [newlyVisible_self] at hnew; cases hnew
        | _ => rw [hsum] at hrel; cases hrel
      | _ => simp [releasePoint] at hrp

private theorem clear_within_imp {L tags : TagSet} {l : Label}
    (h : l.within L = true) : (l.clear tags).within L = true := by
  simp only [Label.within,Label.clear,List.all_eq_true,List.mem_filter] at h ⊢
  intro x hx; exact h x hx.1

private theorem map_zip_self {α β : Type} (xs : List α) (f : α → β) :
    (xs.zip (xs.map f)) = xs.map (fun x => (x,f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem evalPlan_pseudo_nonnew {L : TagSet} {t out : TableTy} {n key : String} {ver : Nat}
    {tags : TagSet} {macs : List MacEntry} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hm : out.membership = t.membership) (ho : out.order = t.order)
    (hf : out.fields = t.fields.map (pseudoField n tags))
    (hprev : lowTable L t a b)
    (hno : ∀ f ∈ t.fields, (pseudoField n tags f).label.within L = true → f.label.within L = true)
    (ev₁ : a.mapM (fun r => (t.names.zip r).mapM (pseudonymCell macs n key ver)) = .ok r₁)
    (ev₂ : b.mapM (fun r => (t.names.zip r).mapM (pseudonymCell macs n key ver)) = .ok r₂) :
    lowTable L out r₁ r₂ := by
  intro hmo
  rw [hm] at hmo
  have hp := hprev hmo
  have hcell : ∀ (fs : List Field) (r r' : List Value),
      r.length = fs.length →
      ((fs.map Field.name).zip r).mapM (pseudonymCell macs n key ver) = .ok r' →
      (∀ f ∈ fs, (pseudoField n tags f).label.within L = true → f.label.within L = true) →
      projRow (confLevel L) (fs.map (pseudoField n tags)) r' =
      ((fs.filter (fun f => f.label.within L)).zip (projRow (confLevel L) fs r)).filterMap
        (fun (f,v) =>
          if (pseudoField n tags f).label.within L then
            match pseudonymCell macs n key ver (f.name,v) with | .ok w => some w | .error _ => none
          else none) := by
    intro fs
    induction fs with
    | nil =>
      intro r r' hl he _
      cases r with | nil => cases he; rfl | cons _ _ => simp at hl
    | cons f fs ih =>
      intro r r' hl he hno'
      cases r with
      | nil => simp at hl
      | cons v vs =>
        simp only [List.length_cons,Nat.succ.injEq] at hl
        simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons] at he
        obtain ⟨w,hw,he⟩ := ok_bind he
        obtain ⟨ws,hws,he⟩ := ok_bind he
        cases he
        have ih' := ih vs ws hl hws (fun g hg => hno' g (List.mem_cons_of_mem _ hg))
        simp only [List.map_cons,projRow,List.zip_cons_cons,List.filterMap_cons,List.filter_cons,confLevel] at ih' ⊢
        by_cases hpf : (pseudoField n tags f).label.within L = true
        · have hfl : f.label.within L = true := hno' f List.mem_cons_self hpf
          simp only [hfl,hpf,↓reduceIte,List.zip_cons_cons,List.filterMap_cons,hw,ih']
        · by_cases hfl : f.label.within L = true
          · simp only [hfl,hpf,Bool.false_eq_true,↓reduceIte,List.zip_cons_cons,List.filterMap_cons,ih']
          · simp only [hfl,hpf,Bool.false_eq_true,↓reduceIte,ih']
  let stepVis : List Value → List Value := fun vs =>
    ((t.fields.filter (fun f => f.label.within L)).zip vs).filterMap
      (fun (f,v) =>
        if (pseudoField n tags f).label.within L then
          match pseudonymCell macs n key ver (f.name,v) with | .ok w => some w | .error _ => none
        else none)
  have hmap : ∀ (xs ys : Rows), typedBag t xs →
      xs.mapM (fun r => (t.names.zip r).mapM (pseudonymCell macs n key ver)) = .ok ys →
      ys.map (visibleRow L out) = (xs.map (visibleRow L t)).map stepVis := by
    intro xs ys htx hev
    rw [List.map_map]
    apply List.ext_getElem (by simp [mapM_length hev])
    intro k hk1 hk2
    have hkx : k < xs.length := by simpa [mapM_length hev] using hk1
    simp only [List.getElem_map,Function.comp_apply,← projRow_confLevel,hf]
    exact hcell t.fields (xs[k]'hkx) (ys[k]'(by simpa using hk1)) (htx.2 _ (List.getElem_mem hkx)).1
      (mapM_getElem hev hkx) hno
  rw [hmap a r₁ ht₁ ev₁,hmap b r₂ ht₂ ev₂,ho]
  cases hord : t.order.within L with
  | true => simp only [hord,↓reduceIte] at hp ⊢; rw [hp]
  | false => simp only [hord,Bool.false_eq_true,↓reduceIte] at hp ⊢; exact hp.map stepVis

theorem evalPlan_suppress_nonnew {L : TagSet} {t baseTy out : TableTy}
    {aggs : List NamedAgg} {coarser tags : TagSet} {drop : Bool} {cols : Option (List String)}
    {flags₁ flags₂ : List (List Bool)} {sum₁ sum₂ base₁ base₂ : Rows}
    (hts₁ : typedBag t sum₁) (hts₂ : typedBag t sum₂)
    (htb₁ : typedBag baseTy base₁) (htb₂ : typedBag baseTy base₂)
    (hprev_s : lowTable L t sum₁ sum₂) (hprev_b : lowTable L baseTy base₁ base₂)
    (hbefore_m : (if !drop then t.membership else t.membership.join (t.all.join baseTy.all)).within L = true)
    (ho : out.order = if !drop then t.order else t.order.join (t.all.join baseTy.all))
    (hf : out.fields = (t.fields.map (suppressedField drop cols aggs coarser tags (t.all.join baseTy.all))).map Prod.fst)
    (hno : ∀ f ∈ t.fields,
      (suppressedField drop cols aggs coarser tags (t.all.join baseTy.all) f).1.label.within L = true →
      (suppressedField drop cols aggs [] [] (t.all.join baseTy.all) f).1.label.within L = true)
    (hflags : sum₁ = sum₂ → base₁ = base₂ → flags₁ = flags₂) :
    lowTable L out (maskRows t drop cols aggs flags₁ sum₁) (maskRows t drop cols aggs flags₂ sum₂) := by
  intro _
  let d := t.all.join baseTy.all
  have hsame_of_d : d.within L = true →
      maskRows t drop cols aggs flags₁ sum₁ = maskRows t drop cols aggs flags₂ sum₂ := by
    intro hd
    obtain ⟨hsa,hba⟩ := (within_join _ _ _).mp hd
    have hs : sum₁ = sum₂ := lowTable_all_eq hts₁ hts₂ hsa hprev_s
    have hb : base₁ = base₂ := lowTable_all_eq htb₁ htb₂ hba hprev_b
    rw [hs,hflags hs hb]
  cases drop with
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hbefore_m
    have hd : d.within L = true := ((within_join _ _ _).mp hbefore_m).2
    rw [hsame_of_d hd]
    split <;> simp
  | false =>
    simp only [Bool.not_false,↓reduceIte] at hbefore_m ho
    by_cases hmask : ∃ f ∈ t.fields,
        maskable false cols aggs f.name = true ∧
        (suppressedField false cols aggs coarser tags d f).1.label.within L = true
    · obtain ⟨f,hf_mem,hmk,hvis⟩ := hmask
      have hbf := hno f hf_mem hvis
      simp only [suppressedField,hmk,↓reduceIte] at hbf
      have hclear_nil : ∀ l : Label, l.clear [] = l := fun l => by cases l; simp [Label.clear]
      have hbf' : (f.label.join d).within L = true := by
        split at hbf
        · rwa [hclear_nil] at hbf
        · exact hbf
      have hd : d.within L = true := ((within_join _ _ _).mp hbf').2
      rw [hsame_of_d hd]
      split <;> simp
    · have hmask' : ∀ f ∈ t.fields, maskable false cols aggs f.name = true →
          (suppressedField false cols aggs coarser tags d f).1.label.within L ≠ true :=
        fun f hfm hmk hv => hmask ⟨f,hfm,hmk,hv⟩
      have hcell_id : ∀ (hide : String → Bool) (r : List Value),
          r.length = t.fields.length →
          visibleRow L out ((t.fields.zip r).map (maskedValue false cols aggs hide)) =
          projRow (confLevel L) out.fields r := by
        intro hide r hlen
        rw [← projRow_confLevel,hf]
        have aux : ∀ (fs : List Field) (vs : List Value), vs.length = fs.length →
            (∀ f ∈ fs, maskable false cols aggs f.name = true →
              (suppressedField false cols aggs coarser tags d f).1.label.within L ≠ true) →
            projRow (confLevel L) ((fs.map (suppressedField false cols aggs coarser tags d)).map Prod.fst)
              ((fs.zip vs).map (maskedValue false cols aggs hide)) =
            projRow (confLevel L) ((fs.map (suppressedField false cols aggs coarser tags d)).map Prod.fst) vs := by
          intro fs
          induction fs with
          | nil => intro vs _ _; cases vs <;> rfl
          | cons f fs ih =>
            intro vs hl hnm
            cases vs with
            | nil => simp at hl
            | cons v vs =>
              simp only [List.length_cons,Nat.succ.injEq] at hl
              simp only [List.map_cons,List.zip_cons_cons,projRow,List.filterMap_cons,confLevel]
              have iht := ih vs hl (fun g hg => hnm g (List.mem_cons_of_mem _ hg))
              simp only [projRow,confLevel] at iht
              by_cases hvis : (suppressedField false cols aggs coarser tags d f).1.label.within L = true
              · have hmk_f : maskable false cols aggs f.name = false := by
                  cases hm_c : maskable false cols aggs f.name with
                  | false => rfl
                  | true => exact absurd hvis (hnm f List.mem_cons_self hm_c)
                simp only [hvis,↓reduceIte,maskedValue,hmk_f,Bool.false_eq_true,iht]
              · simp only [hvis,Bool.false_eq_true,↓reduceIte,iht]
        exact aux t.fields r hlen hmask'
      have hmask_map : ∀ (fl : List (List Bool)) (xs : Rows), typedBag t xs →
          (maskRows t false cols aggs fl xs).map (visibleRow L out) = xs.map (projRow (confLevel L) out.fields) := by
        intro fl xs htx
        unfold maskRows
        simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
        have hfm : ∀ (f : List Value × Nat → String → Bool) (ys : List (List Value × Nat)),
            (∀ p ∈ ys, p.1.length = t.fields.length) →
            (ys.filterMap fun p => some ((t.fields.zip p.1).map (maskedValue false cols aggs (f p)))).map (visibleRow L out) =
            ys.map (fun p => projRow (confLevel L) out.fields p.1) := by
          intro f ys
          induction ys with
          | nil => intro _; rfl
          | cons p ps ih =>
            intro hys
            simp only [List.filterMap_cons,List.map_cons]
            rw [hcell_id _ p.1 (hys p List.mem_cons_self),ih (fun q hq => hys q (List.mem_cons_of_mem _ hq))]
        rw [hfm _ xs.zipIdx (fun p hp => (htx.2 p.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))).1)]
        have hzip_fst : ∀ (k : Nat) (zs : Rows), (zs.zipIdx k).map (fun p => projRow (confLevel L) out.fields p.1) =
            zs.map (projRow (confLevel L) out.fields) := by
          intro k zs
          induction zs generalizing k with
          | nil => rfl
          | cons z zs ih => simp [List.zipIdx_cons,ih]
        exact hzip_fst 0 xs
      have hweaken : ∀ r : List Value, r.length = t.fields.length →
          projRow (confLevel L) out.fields r =
          ((t.fields.filter (fun f => f.label.within L)).zip (visibleRow L t r)).filterMap
            (fun (f,v) => if (suppressedField false cols aggs coarser tags d f).1.label.within L then some v else none) := by
        intro r hlen
        rw [hf,← projRow_confLevel]
        have aux : ∀ (fs : List Field) (vs : List Value), vs.length = fs.length →
            (∀ f ∈ fs, (suppressedField false cols aggs coarser tags d f).1.label.within L = true →
              f.label.within L = true) →
            projRow (confLevel L) ((fs.map (suppressedField false cols aggs coarser tags d)).map Prod.fst) vs =
            ((fs.filter (fun f => f.label.within L)).zip (projRow (confLevel L) fs vs)).filterMap
              (fun (f,v) => if (suppressedField false cols aggs coarser tags d f).1.label.within L then some v else none) := by
          intro fs
          induction fs with
          | nil => intro vs _ _; cases vs <;> rfl
          | cons f fs ih =>
            intro vs hl himp
            cases vs with
            | nil => simp at hl
            | cons v vs =>
              simp only [List.length_cons,Nat.succ.injEq] at hl
              simp only [List.map_cons,projRow,List.zip_cons_cons,List.filterMap_cons,List.filter_cons,confLevel]
              have iht := ih vs hl (fun g hg => himp g (List.mem_cons_of_mem _ hg))
              simp only [projRow,confLevel] at iht
              by_cases hsf : (suppressedField false cols aggs coarser tags d f).1.label.within L = true
              · have hfl : f.label.within L = true := himp f List.mem_cons_self hsf
                simp only [hsf,hfl,↓reduceIte,List.zip_cons_cons,List.filterMap_cons,iht]
              · by_cases hfl : f.label.within L = true
                · simp only [hsf,hfl,Bool.false_eq_true,↓reduceIte,List.zip_cons_cons,List.filterMap_cons,iht]
                · simp only [hsf,hfl,Bool.false_eq_true,↓reduceIte,iht]
        apply aux t.fields r hlen
        intro f hfm hsf
        have hbf := hno f hfm hsf
        have hmk_f : maskable false cols aggs f.name = false := by
          cases hm_c : maskable false cols aggs f.name with
          | false => rfl
          | true => exact absurd hsf (hmask' f hfm hm_c)
        simp only [suppressedField,hmk_f,Bool.false_eq_true,↓reduceIte] at hbf
        have hclear_nil : ∀ l : Label, l.clear [] = l := fun l => by cases l; simp [Label.clear]
        split at hbf
        · rwa [hclear_nil] at hbf
        · exact hbf
      let projOut : List Value → List Value := fun vs =>
        ((t.fields.filter (fun f => f.label.within L)).zip vs).filterMap
          (fun (f,v) => if (suppressedField false cols aggs coarser tags d f).1.label.within L then some v else none)
      have hfactor : ∀ xs : Rows, typedBag t xs →
          xs.map (projRow (confLevel L) out.fields) = (xs.map (visibleRow L t)).map projOut := by
        intro xs htx
        rw [List.map_map]
        exact List.map_congr_left fun r hr => hweaken r (htx.2 r hr).1
      rw [hmask_map flags₁ sum₁ hts₁,hmask_map flags₂ sum₂ hts₂,hfactor sum₁ hts₁,hfactor sum₂ hts₂,ho]
      have hp := hprev_s hbefore_m
      cases hord : t.order.within L with
      | true => simp only [hord,↓reduceIte] at hp ⊢; rw [hp]
      | false => simp only [hord,Bool.false_eq_true,↓reduceIte] at hp ⊢; exact hp.map projOut

end DanaCore
