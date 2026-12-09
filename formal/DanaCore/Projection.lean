import DanaCore.CheckedRows

namespace DanaCore

theorem aligned_cons {f fs v vs} :
    aligned (f::fs) (v::vs) ↔ valueAt f.ty v ∧ aligned fs vs := by
  simp [aligned, and_left_comm]

theorem lookup_value {t row n f} (typed : rowConforms t row) (found : t.lookup n = .ok f) :
    ∃ v, (t.names.zip row).lookup n = some v ∧ valueAt f.ty v := by
  unfold TableTy.lookup at found
  split at found
  · rename_i eq
    cases found
    exact aligned_bindings typed n _ eq
  · cases found

theorem lookup_all (t : TableTy) (ns : List String) (fs : List Field) (found : ns.mapM t.lookup = .ok fs) :
    fs.map Field.name = ns ∧ ∀ f ∈ fs, t.lookup f.name = .ok f := by
  induction ns generalizing fs with
  | nil => cases found; simp
  | cons n ns ih =>
    rw [List.mapM_cons] at found
    cases head : t.lookup n <;> rw [head] at found
    · cases found
    cases tail : ns.mapM t.lookup <;> rw [tail] at found <;> cases found
    obtain ⟨names,valid⟩ := ih _ tail
    have name : ∀ f, t.lookup n = .ok f → f.name = n := by
      intro f h
      unfold TableTy.lookup at h
      split at h
      · rename_i eq
        cases h
        have hn := List.find?_some eq; simpa using hn
      · cases h
    simpa [name _ head,names,head] using valid

theorem projection_sound (t row) (fs : List Field) (typed : rowConforms t row)
    (found : ∀ f ∈ fs, t.lookup f.name = .ok f) :
    aligned fs (project t.names (fs.map Field.name) row) := by
  induction fs with
  | nil => simp [aligned,project]
  | cons f fs ih =>
    obtain ⟨v,lookup,valid⟩ := lookup_value typed (found f List.mem_cons_self)
    simp only [project,List.map_cons,List.filterMap_cons,lookup]
    exact aligned_cons.mpr ⟨valid,ih (fun g hg => found g (List.mem_cons_of_mem _ hg))⟩

theorem aligned_relabel {fs gs : List Field} {vs} (typed : aligned fs vs)
    (types : gs.map Field.ty = fs.map Field.ty) : aligned gs vs := by
  induction fs generalizing gs vs with
  | nil => cases gs <;> simp_all [aligned]
  | cons f fs ih =>
    cases gs <;> cases vs <;> simp [aligned] at typed types ⊢
    obtain ⟨eq,rest⟩ := types
    have tail := ih (by simpa [aligned] using And.intro typed.1 typed.2.2) rest
    simp [aligned] at tail
    exact ⟨tail.1,eq.symm ▸ typed.2.1,tail.2⟩

theorem selected_columns (t out : TableTy) (ns : List String) (rows : Rows) (typed : ∀ r ∈ rows, rowConforms t r)
    (found : ∃ fs, ns.mapM t.lookup = .ok fs ∧ out.fields.map Field.ty = fs.map Field.ty) :
    ∀ r ∈ rows.map (project t.names ns), rowConforms out r := by
  obtain ⟨fs,eq,types⟩ := found
  obtain ⟨names,valid⟩ := lookup_all t ns fs eq
  intro r member
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
  rw [← names]
  exact aligned_relabel (projection_sound _ _ _ (typed x hx) valid) types

end DanaCore

namespace DanaCore

theorem aligned_append {fs gs xs ys} (a : aligned fs xs) (b : aligned gs ys) :
    aligned (fs ++ gs) (xs ++ ys) := by
  refine ⟨by simp [a.1,b.1],?_⟩
  rw [List.zip_append a.1.symm]
  intro pair member
  exact (List.mem_append.mp member).elim (a.2 pair) (b.2 pair)

theorem unique_lookup (t : TableTy) (unique : t.names.Nodup) (f) (member : f ∈ t.fields) :
    t.lookup f.name = .ok f := by
  unfold TableTy.lookup
  suffices t.fields.find? (·.name == f.name) = some f by rw [this]
  unfold TableTy.names at unique
  generalize t.fields = fs at *
  induction fs with
  | nil => contradiction
  | cons g gs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with rfl|mem
    · simp
    · have ne : g.name ≠ f.name := fun eq => fresh (eq ▸ List.mem_map.mpr ⟨f,mem,rfl⟩)
      simp [ne,ih tail mem]

theorem padded_fields (fs : List Field) (shift : Nat) (left d) :
    aligned (fs.map (rightJoinField shift true left d)) (fs.map fun f => ⟨⟨f.ty.base,true⟩,.none⟩) := by
  induction fs with
  | nil => simp [aligned]
  | cons f fs ih => exact aligned_cons.mpr ⟨⟨rfl,rfl⟩,ih⟩

theorem matched_fields (fs vs shift outer left d) (typed : aligned fs vs) :
    aligned (fs.map (rightJoinField shift outer left d))
      (if outer then vs.map (fun v => {v with ty := ⟨v.ty.base,true⟩}) else vs) := by
  induction fs generalizing vs with
  | nil => cases vs <;> simp_all [aligned]
  | cons f fs ih =>
    cases vs with
    | nil => simp [aligned] at typed
    | cons v vs =>
      obtain ⟨⟨ty,valid⟩,tail⟩ := aligned_cons.mp typed
      specialize ih vs tail
      cases outer
      · exact aligned_cons.mpr ⟨⟨ty,valid⟩,ih⟩
      · exact aligned_cons.mpr ⟨⟨by simp [rightJoinField,ty],optional_lift valid (fun _ => rfl)⟩,ih⟩

theorem joined_rows (kind a b ns ys x d) (unique : b.names.Nodup)
    (left : rowConforms a x) (right : ∀ y ∈ ys, rowConforms b y) :
    ∀ row ∈ joinRow kind a b ns ys x, aligned (joinFields kind a b ns d) row := by
  intro row member
  obtain ⟨partner,h,rfl⟩ := List.mem_map.mp member
  have first : aligned (a.fields.map (leftJoinField b (nextStream a) ns (a.grain.covers ns) (b.grain.covers ns))) x := by
    apply aligned_relabel left
    rw [List.map_map]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply,leftJoinField]
    split <;> try rfl
    split <;> rfl
  cases partner with
  | none =>
    cases kind <;> simp [joinPartners,Kind.outer] at h
    all_goals first | exact left | exact aligned_append first (padded_fields _ _ _ _)
  | some y =>
    have hit : y ∈ ys ∧ (kind == .semi || kind == .anti) = false := by
      cases kind <;> simp [joinPartners,Kind.outer] at h ⊢ <;> grind
    unfold joinFields
    rw [hit.2]
    apply aligned_append first
    apply matched_fields
    exact projection_sound b y _ (right y hit.1) (fun f hf => unique_lookup b unique f (List.mem_filter.mp hf).1)

end DanaCore

namespace DanaCore

theorem ok_bind {α β : Type} {x : Except Code α} {f : α → Except Code β} {y}
    (h : (x >>= f) = .ok y) : ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x with
  | error => cases h
  | ok v => exact ⟨v,rfl,h⟩

theorem join_schema (kind a b ns out) (xs ys : Rows) (checked : joinType kind a b ns = .ok out)
    (unique : b.names.Nodup) (left : ∀ x ∈ xs, rowConforms a x)
    (right : ∀ y ∈ ys, rowConforms b y) :
    ∀ row ∈ xs.flatMap (joinRow kind a b ns ys), rowConforms out row := by
  have fields : ∃ d, out.fields = canonicalizeFields (joinFields kind a b ns d) := by
    unfold joinType at checked
    repeat obtain ⟨_,_,checked⟩ := ok_bind checked
    cases checked
    exact ⟨_,rfl⟩
  obtain ⟨d,eq⟩ := fields
  intro row member
  obtain ⟨x,h,hrow⟩ := List.mem_flatMap.mp member
  unfold rowConforms
  rw [eq]
  exact aligned_relabel (joined_rows _ _ _ _ _ _ _ unique (left x h) right _ hrow)
    (canonicalizeFields_types _)

end DanaCore
