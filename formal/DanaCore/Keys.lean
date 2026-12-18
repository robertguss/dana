import DanaCore.Projection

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

theorem row_types {t : TableTy} {r : List Value} (h : rowConforms t r) :
    r.map Value.ty = t.fields.map Field.ty := by
  obtain ⟨len,all⟩ := h
  generalize t.fields = fs at len all
  induction fs generalizing r with
  | nil => cases r with | nil => rfl | cons _ _ => simp at len
  | cons f fs ih =>
    cases r with
    | nil => simp at len
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.map_cons,List.cons.injEq]
      refine ⟨(all (f,v) List.mem_cons_self).1,ih len (fun p hp => all p (List.mem_cons_of_mem _ hp))⟩

theorem symmetric_match (a b ns x y) :
    matchesOn a b ns x y = matchesOn b a ns y x := by
  unfold matchesOn
  dsimp only
  have hany : ∀ (vs : List Value), vs.any (·.payload == .none) = (vs.map Value.payload).any (· == .none) := by
    intro vs; induction vs with | nil => rfl | cons v ws ih => simp [ih]
  rw [hany,hany]
  by_cases h : (project a ns x).map Value.payload = (project b ns y).map Value.payload
  · simp [h]
  · simp [beq_eq_false_iff_ne.mpr h,beq_eq_false_iff_ne.mpr (Ne.symm h)]

theorem left_copy_bound (kind a b ns ys x)
    (types : ∀ y ∈ ys, y.map Value.ty = b.fields.map Field.ty)
    (valid : grainHolds b.names b.grain ys)
    (safe : kind = .semi ∨ kind = .anti ∨ b.grain.covers ns) :
    (joinRow kind a b ns ys x).length ≤ 1 := by
  have shape : ∀ y ∈ ys, y.length = b.names.length := by
    intro y hy
    simpa [TableTy.names] using congrArg List.length (types y hy)
  rw [join_multiplicity]
  rcases safe with rfl|rfl|covered
  · simp [copies]; split <;> decide
  · simp [copies]; split <;> decide
  have bound := unique_matches a b ns x ys types (covers_unique shape valid covered)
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
    (types : ∀ x ∈ xs, x.map Value.ty = a.fields.map Field.ty)
    (valid : grainHolds a.names a.grain xs)
    (safe : kind = .semi ∨ kind = .anti ∨ a.grain.covers ns) :
    (rightContributions kind (fun x z => matchesOn a.names b.names ns x z.1) xs
      (List.zipIdx (ys : Rows))).count y ≤ 1 := by
  have shape : ∀ x ∈ xs, x.length = a.names.length := by
    intro x hx
    simpa [TableTy.names] using congrArg List.length (types x hx)
  rw [right_multiplicity]
  split
  · decide
  rename_i active
  have covered : a.grain.covers ns := by
    rcases safe with rfl|rfl|h <;> simp_all
  have bound := unique_matches b a ns y.1 xs types (covers_unique shape valid covered)
  simp only [symmetric_match a.names b.names]
  exact Nat.mul_le_mul bound (index_count _ _ _)

end DanaCore

namespace DanaCore

theorem inner_single_right (kind : Kind) (a b : TableTy) (ns) (xs : Rows) (y)
    (inner : kind.outer = false) (ordinary : kind ≠ .semi ∧ kind ≠ .anti) :
    (xs.flatMap (joinRow kind a b ns [y])).length =
      (xs.filter (matchesOn b.names a.names ns y)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,join_multiplicity,List.filter_cons,List.filter_cons]
    rw [symmetric_match a.names b.names]
    cases kind <;> simp [Kind.outer,copies] at inner ordinary ⊢ <;> split <;> simp [Nat.add_comm]

theorem join_singleton (kind a b ns xs ys g)
    (leftTypes : ∀ x ∈ xs, x.map Value.ty = a.fields.map Field.ty)
    (rightTypes : ∀ y ∈ ys, y.map Value.ty = b.fields.map Field.ty)
    (left : grainHolds a.names a.grain xs) (right : grainHolds b.names b.grain ys)
    (checked : joinGrain kind a b ns = .ok g) (single : g.singleton) :
    (xs.flatMap (joinRow kind a b ns ys)).length ≤ 1 := by
  have leftShape : ∀ x ∈ xs, x.length = a.names.length := fun x hx => by
    simpa [TableTy.names] using congrArg List.length (leftTypes x hx)
  have fromLeft (small : xs.length ≤ 1)
      (safe : kind = .semi ∨ kind = .anti ∨ b.grain.covers ns) :
      (xs.flatMap (joinRow kind a b ns ys)).length ≤ 1 := by
    match xs with
    | [] => simp
    | [x] => simpa using left_copy_bound kind a b ns ys x rightTypes right safe
    | _::_::_ => simp at small
  unfold joinGrain at checked
  split at checked
  · rename_i h
    cases checked
    simp at h
    exact fromLeft (left.1 single) (h.imp_right Or.inl)
  rename_i ordinary
  simp at ordinary
  repeat obtain ⟨_,_,checked⟩ := ok_bind checked
  cases checked
  simp at single
  rcases single with ⟨h,safe⟩|⟨⟨inner,h⟩,safe⟩
  · exact fromLeft (left.1 h) (.inr (.inr safe))
  have small := right.1 h
  match ys with
  | [] =>
    cases kind <;> simp [Kind.outer] at inner ordinary
    all_goals
      have zero (zs : Rows) : (zs.map (fun _ => (0 : Nat))).sum = 0 := by induction zs <;> simp_all
      simp [joinRow,joinPartners,Kind.outer,zero]
  | [y] =>
    rw [inner_single_right _ _ _ _ _ _ inner ordinary]
    exact unique_matches _ _ _ _ _ leftTypes (covers_unique leftShape left safe)
  | _::_::_ => simp at small

end DanaCore
