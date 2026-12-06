import DanaCore.JoinLineage

namespace DanaCore

theorem first_map (f : α → β) (key : β → List Value) (xs : List α) :
    (firstPer (key ∘ f) xs).map f = firstPer key (xs.map f) := by
  induction xs using firstPer.induct (key ∘ f) with
  | case1 => simp [firstPer]
  | case2 x xs ih =>
    rw [firstPer,List.map_cons,List.map_cons,firstPer,List.filter_map]
    simp at ih
    exact congrArg (f x :: ·) ih

def retainedIndices (key : List Value → List Value) (rows : Rows) :=
  firstPer (key ∘ Prod.fst) rows.zipIdx

theorem retained_rows (key rows) :
    (retainedIndices key rows).map Prod.fst = firstPer key rows := by
  rw [retainedIndices,first_map]
  simp

def determined (u : Occurrence) (lineage : α → Lineage) (key : α → List Value) (xs : List α) :=
  ∃ value, ∀ x ∈ xs, (lineage x).count u = 0 ∨ ((lineage x).count u = 1 ∧ key x = value)

theorem determined_mass (u) (lineage : α → Lineage) (key xs) (cert : determined u lineage key xs)
    (unique : (xs.map key).Nodup) : multiplicity u lineage xs ≤ 1 := by
  obtain ⟨v,cert⟩ := cert
  induction xs with
  | nil => simp [multiplicity]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [multiplicity,List.map_cons,List.sum_cons]
    rcases cert x List.mem_cons_self with zero|⟨one,eq⟩
    · rw [zero,Nat.zero_add]
      exact ih tail (fun y h => cert y (List.mem_cons_of_mem _ h))
    have absent : ∀ y ∈ xs, (lineage y).count u = 0 := by
      intro y h
      rcases cert y (List.mem_cons_of_mem _ h) with z|⟨_,same⟩
      · exact z
      · exact False.elim (fresh (List.mem_map.mpr ⟨y,h,same.trans eq.symm⟩))
    rw [one,List.map_congr_left (g := fun _ => 0) absent,sum_const]
    simp

theorem recovered_mass (u lineage) (key : List Value → List Value) (rows : Rows)
    (cert : determined u lineage (key ∘ Prod.fst) rows.zipIdx) :
    multiplicity u lineage (retainedIndices key rows) ≤ 1 := by
  obtain ⟨v,cert⟩ := cert
  exact determined_mass _ _ _ _ ⟨v,fun x h => cert x (firstPer_subset _ _ _ h)⟩ (first_keys _ _)

theorem base_determined (u domain) (rows : Rows) (key : List Value → List Value) :
    determined u (baseOccurrence domain) (key ∘ Prod.fst) rows.zipIdx := by
  refine ⟨key (rows[u.index]?.getD []),?_⟩
  rintro ⟨x,i⟩ h
  have found : rows[i]? = some x := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp h).2
  by_cases eq : Occurrence.mk domain i = u
  · subst u; simp [baseOccurrence,found]
  · simp [baseOccurrence,eq]

theorem transport_determinant {u} {lineage : α → Lineage} {key xs} (cert : determined u lineage key xs)
    (ys : List β) (parent : β → Option α) (out : β → List Value)
    (source : ∀ y ∈ ys, ∀ x, parent y = some x → x ∈ xs)
    (intact : ∀ y ∈ ys, ∀ x, parent y = some x → out y = key x) :
    determined u (fun y => ((parent y).map lineage).getD []) out ys := by
  obtain ⟨v,cert⟩ := cert
  refine ⟨v,?_⟩
  intro y hy
  cases h : parent y with
  | none => simp [h]
  | some x => simpa [h,intact y hy x h] using cert x (source y hy x h)

end DanaCore
