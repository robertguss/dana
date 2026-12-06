import DanaCore.RequestObservation

namespace DanaCore

def baselineReleaseType (p : Program) (i : Nat) (op : Op) (c : Context) : Option TableTy :=
  match releasePoint op with
  | none => none
  | some (j,_) =>
    match (p.plans.take i)[j]? with
    | none => none
    | some q =>
      match op with
      | .shuffle _ | .declassify .. => some q.ty
      | .pseudonymize _ n _ _ =>
        some (retain {q.ty with fields := q.ty.fields.map (pseudoField n [])} (q.ty.names.erase n))
      | .groups _ k person mode =>
        (suppressionType p q {c with approvals := [], coarser := []} [] [] k person (mode == .drop) none).toOption
      | .cells _ k person cols =>
        (suppressionType p q {c with approvals := [], coarser := []} [] [] k person false (some cols)).toOption
      | _ => none

def newlyVisible (L : TagSet) (before after : TableTy) : Bool :=
  after.membership.within L && (!before.membership.within L ||
    (before.fields.zip after.fields).any (fun (a,b) => !a.label.within L && b.label.within L))

private def releaseSites (L : TagSet) (r : Request) : List (Nat × TableTy × Rows) :=
  if r.context.approvals.isEmpty || r.tests.length != r.program.tests.length then [] else
  match check r.program (some r.context),prepareSources r.program r.context r.live with
  | .ok (),some sources =>
    (evaluatedPrefix r sources).bags.toList.zipIdx.filterMap fun (rows,i) => do
      guard (r.context.approvals.any (·.1 == i))
      let q ← r.program.plans[i]?
      let before ← baselineReleaseType r.program i q.op r.context
      guard (newlyVisible L before q.ty)
      return (i,q.ty,rows)
  | _,_ => []

inductive Disclosure where
  | ordered (rows : Rows)
  | unordered (bag : Quot (@List.Perm (List Value)))

def disclosure (L : TagSet) (t : TableTy) (rows : Rows) :=
  let visible := rows.map (visibleRow L t)
  if t.order.within L then Disclosure.ordered visible else .unordered (Quot.mk _ visible)

def releaseTrace (L : TagSet) (r : Request) : List (Nat × Disclosure) :=
  (releaseSites L r).map fun (i,t,rows) => (i,disclosure L t rows)

def releaseViews (handle : Payload → String) (L : TagSet) (r : Request) :=
  (releaseSites L r).map fun (i,t,rows) =>
    let xs := rows.map (rendered handle L t)
    (i,if t.order.within L then xs else xs.mergeSort)

def renderDisclosure (handle : Payload → String) (L : TagSet) (p : Program)
    (entry : Nat × Disclosure) : Nat × List String :=
  let fields := (p.plans[entry.1]?.map (fun q => q.ty.fields)).getD []
  let render := fun vs => (Sx.seq (renderVisible handle L fields vs)).render
  (entry.1,match entry.2 with
    | .ordered xs => xs.map render
    | .unordered bag => Quot.lift (fun xs => (xs.map render).mergeSort)
        (fun _ _ h => sorted_bag (List.Perm.map render h)) bag)

theorem no_release (L r) (empty : r.context.approvals = []) : releaseTrace L r = [] := by
  simp [releaseTrace,releaseSites,empty]

private theorem site_checked (L r i t rows) (h : (i,t,rows) ∈ releaseSites L r) :
    (∃ reason tags, (i,reason,tags) ∈ r.context.approvals) ∧
    ∃ q, r.program.plans[i]? = some q ∧ q.ty = t := by
  unfold releaseSites at h
  split at h
  · contradiction
  split at h
  · obtain ⟨⟨xs,j⟩,_,eq⟩ := List.mem_filterMap.mp h
    simp [Option.bind_eq_some_iff,guard] at eq
    grind
  · contradiction

theorem release_authorized (L r i projection) (h : (i,projection) ∈ releaseTrace L r) :
    ∃ reason tags, (i,reason,tags) ∈ r.context.approvals := by
  obtain ⟨⟨j,t,rows⟩,mem,eq⟩ := List.mem_map.mp h
  cases eq
  exact (site_checked _ _ _ _ _ mem).1

theorem release_rendering (handle L r) :
    releaseViews handle L r = (releaseTrace L r).map (renderDisclosure handle L r.program) := by
  unfold releaseViews releaseTrace
  rw [List.map_map]
  apply List.map_congr_left
  rintro ⟨i,t,rows⟩ mem
  obtain ⟨q,h,rfl⟩ := (site_checked _ _ _ _ _ mem).2
  simp only [Function.comp_apply,disclosure]
  split <;> simp [renderDisclosure,h,rendered,Function.comp_def] <;> rfl

end DanaCore

namespace DanaCore

theorem same_releases (L p ctx tests a b sources)
    (left : prepareSources p ctx a = some sources) (right : prepareSources p ctx b = some sources)
    (same : evaluatedPrefix ⟨p,ctx,a,tests⟩ sources = evaluatedPrefix ⟨p,ctx,b,tests⟩ sources) :
    releaseTrace L ⟨p,ctx,a,tests⟩ = releaseTrace L ⟨p,ctx,b,tests⟩ := by
  simp only [releaseTrace,releaseSites,left,right]
  split <;> try rfl
  cases check p (some ctx) <;> simp [same]

theorem perm_of_quot_eq {α : Type} {a b : List α}
    (h : Quot.mk (@List.Perm α) a = Quot.mk (@List.Perm α) b) : a.Perm b := by
  let f : Quot (@List.Perm α) → Prop :=
    Quot.lift (fun xs => xs.Perm b) (fun _ _ hp => propext ⟨fun q => hp.symm.trans q,fun q => hp.trans q⟩)
  have hb : f (Quot.mk _ b) := List.Perm.refl b
  rw [← h] at hb
  exact hb

theorem disclosure_lowTable {L t a b} (h : disclosure L t a = disclosure L t b) : lowTable L t a b := by
  intro _
  unfold disclosure at h
  cases ho : t.order.within L with
  | true =>
    simp only [ho,↓reduceIte] at h ⊢
    exact Disclosure.ordered.inj h
  | false =>
    simp only [ho,Bool.false_eq_true,↓reduceIte] at h ⊢
    exact perm_of_quot_eq (Disclosure.unordered.inj h)

theorem releaseTrace_mem_unique {L r sources i q before rows}
    (hchk : check r.program (some r.context) = .ok ())
    (hprep : prepareSources r.program r.context r.live = some sources)
    (htests : r.tests.length = r.program.tests.length)
    (happ : r.context.approvals.any (·.1 == i) = true)
    (hq : r.program.plans[i]? = some q)
    (hpre : baselineReleaseType r.program i q.op r.context = some before)
    (hnew : newlyVisible L before q.ty = true)
    (hbag : (evaluatedPrefix r sources).bags[i]? = some rows) :
    (i,disclosure L q.ty rows) ∈ releaseTrace L r ∧
    ∀ d, (i,d) ∈ releaseTrace L r → d = disclosure L q.ty rows := by
  have hne : r.context.approvals.isEmpty = false := by
    cases h : r.context.approvals with
    | nil => simp [h] at happ
    | cons _ _ => rfl
  have hmem_zip : (rows,i) ∈ (evaluatedPrefix r sources).bags.toList.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simpa [Array.getElem?_toList] using hbag
  constructor
  · apply List.mem_map.mpr
    refine ⟨(i,q.ty,rows),?_,rfl⟩
    unfold releaseSites
    simp only [hne,htests,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,↓reduceIte,hchk,hprep]
    apply List.mem_filterMap.mpr
    refine ⟨(rows,i),hmem_zip,?_⟩
    simp [guard,happ,hq,hpre,hnew]
  · intro d hd
    obtain ⟨⟨j,t,rs⟩,hm,heq⟩ := List.mem_map.mp hd
    cases heq
    unfold releaseSites at hm
    simp only [hne,htests,bne_self_eq_false,Bool.or_self,Bool.false_eq_true,↓reduceIte,hchk,hprep] at hm
    obtain ⟨⟨rs',j'⟩,hmz,hfm⟩ := List.mem_filterMap.mp hm
    simp [Option.bind_eq_some_iff,guard] at hfm
    obtain ⟨_,q',hq',b',_,hnew',ej,et,ers⟩ := hfm
    subst ej; subst et; subst ers
    have hget : (evaluatedPrefix r sources).bags[j']? = some rs' := by
      have := List.mem_zipIdx_iff_getElem?.mp hmz
      simpa [Array.getElem?_toList] using this
    rw [hbag] at hget; cases hget
    rw [hq] at hq'; cases hq'
    rfl

end DanaCore
