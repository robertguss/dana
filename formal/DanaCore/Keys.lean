import DanaCore.Grain

namespace DanaCore

def grainHolds (names : List String) (g : Grain) (rows : Rows) :=
  (g.singleton → rows.length ≤ 1) ∧ ∀ k ∈ g.keys, keyUnique (project names k) rows

theorem lookup_shape (ns : List String) (a b : List Value) (size : a.length = b.length) (n : String) :
    ((ns.zip a).lookup n).isSome = ((ns.zip b).lookup n).isSome := by
  induction ns generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a <;> cases b <;> simp at size ⊢
    simp only [List.lookup]
    cases n == x <;> simp_all
    exact ih _ _ size

theorem project_agree (ns k a b) (size : a.length = b.length) :
    project ns k a = project ns k b ↔
      ∀ n ∈ k, (ns.zip a).lookup n = (ns.zip b).lookup n := by
  induction k with
  | nil => simp [project]
  | cons n k ih =>
    have shape := lookup_shape ns a b size n
    unfold project at *
    cases ha : (ns.zip a).lookup n <;> cases hb : (ns.zip b).lookup n <;>
      simp only [ha,hb] at shape <;> simp [ha,hb,ih] <;> contradiction

theorem key_superset {ns rows k more}
    (shape : ∀ r ∈ rows, r.length = ns.length)
    (key : keyUnique (project ns k) rows) (sub : ∀ n ∈ k, n ∈ more) :
    keyUnique (project ns more) rows := by
  unfold keyUnique at *
  rw [List.pairwise_map,List.pairwise_iff_getElem] at *
  intro i j hi hj lt eq
  have len := (shape _ (List.getElem_mem hi)).trans (shape _ (List.getElem_mem hj)).symm
  exact key i j hi hj lt ((project_agree _ _ _ _ len).mpr fun n h =>
    (project_agree _ _ _ _ len).mp eq n (sub n h))

theorem singleton_key {rows : Rows} (small : rows.length ≤ 1) (key) : keyUnique key rows := by
  rw [keyUnique,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj lt
  omega

theorem empty_key {ns rows} (key : keyUnique (project ns []) rows) : rows.length ≤ 1 := by
  by_cases h : rows.length ≤ 1
  · exact h
  have eq := indexed_unique key ⟨0,by omega⟩ ⟨1,by omega⟩ rfl
  have impossible := congrArg Fin.val eq
  cases impossible

theorem normalize_sound {ns g rows} (shape : ∀ r ∈ rows, r.length = ns.length)
    (valid : grainHolds ns g rows) : grainHolds ns (normalize g) rows := by
  unfold normalize
  split
  · rename_i single
    have small : rows.length ≤ 1 := by
      simp at single
      exact single.elim valid.1 (fun h => empty_key (valid.2 [] h))
    exact ⟨fun _ => small,fun _ _ => singleton_key small _⟩
  · refine ⟨by simp,?_⟩
    intro k hk
    obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp
      (List.mem_filter.mp (List.mem_mergeSort.mp hk)).1)
    exact key_superset shape (valid.2 orig mem) (by simp)

theorem covers_unique {ns g rows k} (shape : ∀ r ∈ rows, r.length = ns.length)
    (valid : grainHolds ns g rows) (covered : g.covers k) : keyUnique (project ns k) rows := by
  simp [Grain.covers,subsetNames] at covered
  rcases covered with h|⟨key,mem,sub⟩
  · exact singleton_key (valid.1 h) _
  · exact key_superset shape (valid.2 key mem) sub

end DanaCore

namespace DanaCore

theorem symmetric_match (a b ns x y) :
    matchesOn a b ns x y = matchesOn b a ns y x := by
  unfold matchesOn
  by_cases h : project a ns x = project b ns y
  · simp [h]
  · simp [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem left_copy_bound (kind a b ns ys x)
    (shape : ∀ y ∈ ys, y.length = b.names.length)
    (valid : grainHolds b.names b.grain ys)
    (safe : kind = .semi ∨ kind = .anti ∨ b.grain.covers ns) :
    (joinRow kind a b ns ys x).length ≤ 1 := by
  rw [join_multiplicity]
  rcases safe with rfl|rfl|covered
  · simp [copies]; split <;> decide
  · simp [copies]; split <;> decide
  have bound := unique_matches a b ns x ys (covers_unique shape valid covered)
  cases kind <;> simp [copies,Kind.outer] <;> first | omega | split <;> omega

theorem index_count (rows : Rows) (start : Nat) (y : List Value × Nat) :
    (rows.zipIdx start).count y ≤ 1 := by
  induction rows generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.count_cons]
    split
    · rename_i eq
      have same := beq_iff_eq.mp eq
      subst y
      have absent : (x,start) ∉ xs.zipIdx (start+1) := by
        simp [List.mem_zipIdx_iff_le_and_getElem?_sub]
        omega
      simp [List.count_eq_zero_of_not_mem absent]
    · simpa using ih (start+1)

theorem right_copy_bound (kind : Kind) (a b : TableTy) (ns) (xs ys : Rows) (y : List Value × Nat)
    (shape : ∀ x ∈ xs, x.length = a.names.length)
    (valid : grainHolds a.names a.grain xs)
    (safe : kind = .semi ∨ kind = .anti ∨ a.grain.covers ns) :
    (rightContributions kind (fun x z => matchesOn a.names b.names ns x z.1) xs
      (List.zipIdx (ys : Rows))).count y ≤ 1 := by
  rw [right_multiplicity]
  split
  · decide
  rename_i active
  have covered : a.grain.covers ns := by
    rcases safe with rfl|rfl|h <;> simp_all
  have bound := unique_matches b a ns y.1 xs (covers_unique shape valid covered)
  simp only [symmetric_match a.names b.names]
  exact Nat.mul_le_mul bound (index_count _ _ _)

end DanaCore
