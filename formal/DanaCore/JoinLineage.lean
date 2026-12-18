import DanaCore.KeySoundness

namespace DanaCore

abbrev MatchRow := IndexedRow × Option IndexedRow

def matchRows (kind : Kind) (a b : TableTy) (ns : List String) (xs ys : Rows) : List MatchRow :=
  xs.zipIdx.flatMap fun x =>
    (joinPartners kind (ys.zipIdx.filter fun y => matchesOn a.names b.names ns x.1 y.1)).map (x,·)

theorem match_erase (kind a b ns xs ys) :
    (matchRows kind a b ns xs ys).map (fun pair => joined kind b ns pair.1.1 (pair.2.map Prod.fst)) =
      xs.flatMap (joinRow kind a b ns ys) := by
  unfold matchRows
  rw [List.map_flatMap]
  have eq := List.flatMap_map Prod.fst (joinRow kind a b ns ys) xs.zipIdx
  rw [show xs.zipIdx.map Prod.fst = xs by simp] at eq
  rw [eq]
  simp only [List.map_map,Function.comp_def,indexed_join]

def fromLeft (lineage : IndexedRow → Lineage) (pair : MatchRow) := lineage pair.1

def fromRight (lineage : IndexedRow → Lineage) (pair : MatchRow) :=
  (pair.2.map lineage).getD []

theorem mass_blocks (u : Occurrence) (lineage : β → Lineage) (xs : List α) (f : α → List β) :
    multiplicity u lineage (xs.flatMap f) = (xs.map (multiplicity u lineage ∘ f)).sum := by
  induction xs <;> simp_all [multiplicity]

theorem sum_const (xs : List α) (n : Nat) : (xs.map fun _ => n).sum = xs.length * n := by
  induction xs <;> simp_all [Nat.add_mul,Nat.add_comm]

theorem left_mass (u lineage kind a b ns xs ys) :
    multiplicity u (fromLeft lineage) (matchRows kind a b ns xs ys) =
      (xs.zipIdx.map (fun x => (joinRow kind a b ns ys x.1).length * (lineage x).count u)).sum := by
  rw [matchRows,mass_blocks]
  congr 1
  apply List.map_congr_left
  intro x _
  have eq := congrArg List.length (indexed_join kind a b ns ys x.1)
  rw [List.length_map] at eq
  simp only [Function.comp_apply,multiplicity,List.map_map,Function.comp_def,fromLeft,sum_const,eq]

theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map (f x)).sum).sum = (ys.map fun y => (xs.map (fun x => f x y)).sum).sum := by
  induction xs with
  | nil => simp [sum_const]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem sum_hits (xs : List α) (hit : α → Bool) (n : Nat) :
    (xs.map fun x => if hit x then n else 0).sum = (xs.filter hit).length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : hit x <;> simp [h,ih,Nat.add_mul,Nat.add_comm]

theorem partner_mass (u lineage kind x) (ys : List IndexedRow) (hit : IndexedRow → Bool) :
    multiplicity u (fromRight lineage) ((joinPartners kind (ys.filter hit)).map (x,·)) =
      (ys.map fun y => if kind != .semi && kind != .anti && hit y then (lineage y).count u else 0).sum := by
  have filtered : multiplicity u lineage (ys.filter hit) =
      (ys.map fun y => if hit y then (lineage y).count u else 0).sum := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      cases h : hit y <;> simp [multiplicity,h] at ih ⊢ <;> exact ih
  cases h : ys.filter hit <;> rw [h] at filtered <;>
    cases kind <;> simp [joinPartners,Kind.outer,multiplicity,fromRight,Function.comp_def,sum_const] at filtered ⊢ <;>
    exact filtered

theorem right_mass (u lineage kind a b ns xs ys) :
    multiplicity u (fromRight lineage) (matchRows kind a b ns xs ys) =
      (ys.zipIdx.map fun y =>
        (xs.filter fun x => kind != .semi && kind != .anti && matchesOn b.names a.names ns y.1 x).length *
          (lineage y).count u).sum := by
  rw [matchRows,mass_blocks]
  simp only [Function.comp_def,partner_mass]
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [sum_hits]
  have eq := List.filter_map (f := Prod.fst)
    (p := fun x => kind != .semi && kind != .anti && matchesOn b.names a.names ns y.1 x) (l := xs.zipIdx)
  simp at eq
  rw [eq,List.length_map]
  simp [Function.comp_def,symmetric_match a.names b.names]

end DanaCore

namespace DanaCore

theorem bounded_weights (xs : List α) (weight mass : α → Nat)
    (small : ∀ x ∈ xs, weight x ≤ 1) :
    (xs.map fun x => weight x * mass x).sum ≤ (xs.map mass).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by simpa using Nat.mul_le_mul_right (mass x) (small x List.mem_cons_self))
      (ih (fun y h => small y (List.mem_cons_of_mem _ h)))

theorem left_inherited (u lineage kind a b ns xs ys)
    (valid : keyBag b ys) (safe : kind = .semi ∨ kind = .anti ∨ b.grain.covers ns) :
    multiplicity u (fromLeft lineage) (matchRows kind a b ns xs ys) ≤
      multiplicity u lineage xs.zipIdx := by
  rw [left_mass]
  apply bounded_weights
  intro x _
  exact left_copy_bound _ _ _ _ _ _ (fun y h => row_types (valid.1.2 y h)) valid.2 safe

theorem right_inherited (u lineage kind a b ns xs ys)
    (valid : keyBag a xs) (safe : kind = .semi ∨ kind = .anti ∨ a.grain.covers ns) :
    multiplicity u (fromRight lineage) (matchRows kind a b ns xs ys) ≤
      multiplicity u lineage ys.zipIdx := by
  rw [right_mass]
  apply bounded_weights
  intro y _
  have empty : xs.filter (fun _ => false) = [] := by induction xs <;> simp_all
  rcases safe with rfl|rfl|covered
  · simp [empty]
  · simp [empty]
  have key := covers_unique (fun x h => row_width (valid.1.2 x h)) valid.2 covered
  have bound := unique_matches b a ns y.1 xs (fun x h => row_types (valid.1.2 x h)) key
  cases kind <;> simp [empty] <;> exact bound

end DanaCore
