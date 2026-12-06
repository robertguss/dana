import DanaCore.Eval

namespace DanaCore

def keyUnique (key : List Value → List Value) (rows : Rows) : Prop :=
  (rows.map key).Pairwise (· ≠ ·)

theorem indexed_unique {key rows} (h : keyUnique key rows) (i j : Fin rows.length)
    (same : key rows[i] = key rows[j]) : i = j := by
  have distinct : ∀ a b : Fin rows.length, a.val < b.val → key rows[a] ≠ key rows[b] := by
    intro a b lt
    have p := List.pairwise_iff_getElem.mp h a.val b.val (by simp) (by simp) lt
    simpa using p
  rcases (show i.val < j.val ∨ i.val = j.val ∨ j.val < i.val by omega) with lt|eq|gt
  · exact False.elim (distinct i j lt same)
  · exact Fin.ext eq
  · exact False.elim (distinct j i gt same.symm)

theorem firstPer_subset (key : α → List Value) (rows) : ∀ x ∈ firstPer key rows, x ∈ rows := by
  induction rows using firstPer.induct key with
  | case1 => simp [firstPer]
  | case2 x xs ih =>
    simp at ih
    rw [firstPer]
    intro y hy
    rcases List.mem_cons.mp hy with rfl|tail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih y tail).1

theorem first_keys (key : α → List Value) (rows) : ((firstPer key rows).map key).Nodup := by
  induction rows using firstPer.induct key with
  | case1 => simp [firstPer]
  | case2 x xs ih =>
    simp at ih
    rw [firstPer]
    unfold List.Nodup at *
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    have diff := (List.mem_filter.mp (firstPer_subset _ _ y hy)).2
    exact (show key y ≠ key x by simpa using diff).symm

theorem dedupe_unique (key rows) : keyUnique key (firstPer key rows) := first_keys key rows

theorem certified_recovery (key rows) (origin : List Value → Nat)
    (cert : ∀ x ∈ rows, ∀ y ∈ rows, origin x = origin y → key x = key y)
    (i j : Fin (firstPer key rows).length)
    (same : origin (firstPer key rows)[i] = origin (firstPer key rows)[j]) : i = j := by
  apply indexed_unique (dedupe_unique key rows)
  exact cert _ (firstPer_subset _ _ _ (List.getElem_mem _)) _
    (firstPer_subset _ _ _ (List.getElem_mem _)) same

def copies (kind : Kind) (matchesCount : Nat) : Nat :=
  match kind with
  | .semi => if matchesCount = 0 then 0 else 1
  | .anti => if matchesCount = 0 then 1 else 0
  | _ => if kind.outer then max 1 matchesCount else matchesCount

theorem join_multiplicity (kind a b ns ys x) :
    (joinRow kind a b ns ys x).length =
      copies kind (ys.filter (matchesOn a.names b.names ns x)).length := by
  unfold joinRow
  cases ys.filter (matchesOn a.names b.names ns x) <;>
    cases kind <;> simp [joinPartners,copies,Kind.outer,Nat.max_eq_right]

theorem limit_singleton (rows : Rows) (n : Nat) (small : n ≤ 1) :
    (rows.take n).length ≤ 1 := by
  simp only [List.length_take]
  omega

end DanaCore

namespace DanaCore

structure Occurrence where
  domain : Nat
  index : Nat
  deriving DecidableEq

abbrev Lineage := List Occurrence

def multiplicity (u : Occurrence) (lineage : α → Lineage) (xs : List α) : Nat :=
  (xs.map fun x => (lineage x).count u).sum

theorem multiplicity_flatten (u : Occurrence) (lineage : α → Lineage) (xs : List α) :
    multiplicity u lineage xs = (xs.flatMap lineage).count u := by
  simp [multiplicity,List.flatMap_def,List.count_flatten,Function.comp_def]

theorem subbag_bound (u : Occurrence) (lineage : α → Lineage) {xs ys : List α}
    (sub : xs.Sublist ys) : multiplicity u lineage xs ≤ multiplicity u lineage ys := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp [multiplicity] at *; omega
  | cons_cons _ _ ih => simp [multiplicity] at *; omega

theorem perm_sum {a b : List Nat} (perm : a.Perm b) : a.sum = b.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

theorem partition_mass {α β : Type _} [BEq β] [LawfulBEq β] (u : Occurrence) (lineage : α → Lineage)
    (key : α → β) (keys : List β) (unique : keys.Nodup) (xs : List α) :
    (keys.map fun k => multiplicity u lineage (xs.filter fun x => key x == k)).sum ≤
      multiplicity u lineage xs := by
  induction keys generalizing xs with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    let selected := fun x => key x == k
    let other := xs.filter fun x => !(selected x)
    have unchanged (j) (mem : j ∈ ks) :
        other.filter (fun x => key x == j) = xs.filter (fun x => key x == j) := by
      have ne : j ≠ k := by intro eq; subst j; contradiction
      unfold other
      rw [List.filter_filter]
      congr 1
      funext x
      by_cases h : key x = j <;> simp [selected,h,ne]
    have tail := ih rest other
    have equal : (ks.map fun j => multiplicity u lineage (other.filter fun x => key x == j)) =
        ks.map (fun j => multiplicity u lineage (xs.filter fun x => key x == j)) := by
      apply List.map_congr_left
      intro j mem
      rw [unchanged j mem]
    rw [equal] at tail
    have split := perm_sum ((List.filter_append_perm selected xs).map (fun x => (lineage x).count u))
    rw [List.map_append,List.sum_append] at split
    change multiplicity u lineage (xs.filter selected) + multiplicity u lineage other = multiplicity u lineage xs at split
    rw [List.map_cons,List.sum_cons,← split]
    exact Nat.add_le_add_left tail _

theorem regroup_bound {α : Type} (u : Occurrence) (lineage : α → Lineage) (key : α → List Value)
    (keys : List (List Value)) (unique : keys.Nodup) (xs : List α)
    (current : multiplicity u lineage xs ≤ 1) :
    multiplicity u (fun k => (xs.filter (fun x => key x == k)).flatMap lineage) keys ≤ 1 := by
  have bound := Nat.le_trans (partition_mass u lineage key keys unique xs) current
  simp only [multiplicity_flatten] at bound
  exact bound

theorem window_bound (u : Occurrence) (lineage : α → Lineage) (xs : List α)
    (inPart present : α → Bool) (order : α → α → Bool) (stop width : Nat)
    (current : multiplicity u lineage xs ≤ 1) :
    multiplicity u lineage (((((xs.filter inPart).mergeSort order).take stop).drop
      (stop-width)).filter present) ≤ 1 := by
  have h := subbag_bound u lineage (List.filter_sublist (p := inPart) (l := xs))
  have eq := perm_sum ((List.mergeSort_perm (xs.filter inPart) order).map (fun x => (lineage x).count u))
  change multiplicity u lineage ((xs.filter inPart).mergeSort order) = multiplicity u lineage (xs.filter inPart) at eq
  rw [← eq] at h
  exact Nat.le_trans (subbag_bound u lineage (List.filter_sublist.trans
    ((List.drop_sublist _ _).trans (List.take_sublist _ _)))) (Nat.le_trans h current)

theorem unique_matches (a b : TableTy) (ns : List String) (x : List Value) (ys : Rows)
    (unique : keyUnique (project b.names ns) ys) :
    (ys.filter (matchesOn a.names b.names ns x)).length ≤ 1 := by
  have sub := List.filter_sublist (p := matchesOn a.names b.names ns x) (l := ys)
  have pair := unique.sublist (sub.map (project b.names ns))
  have equal : ∀ y ∈ ys.filter (matchesOn a.names b.names ns x),
      project a.names ns x = project b.names ns y := by
    intro y hy
    have h := (List.mem_filter.mp hy).2
    simp [matchesOn] at h
    exact h.2
  generalize ys.filter (matchesOn a.names b.names ns x) = hits at pair equal ⊢
  cases hits with
  | nil => simp
  | cons y rest =>
    cases rest with
    | nil => simp
    | cons z zs =>
      have diff := (List.pairwise_cons.mp pair).1 (project b.names ns z) (by simp)
      exact False.elim (diff ((equal y (by simp)).symm.trans (equal z (by simp))))

end DanaCore

namespace DanaCore

def rightContributions (kind : Kind) (hit : α → β → Bool) (xs : List α) (ys : List β) :=
  xs.flatMap fun x => (joinPartners kind (ys.filter (hit x))).filterMap id

theorem partner_values (kind : Kind) (hits : List α) :
    (joinPartners kind hits).filterMap id =
      if kind == .semi || kind == .anti then [] else hits := by
  cases kind <;> cases hits <;> simp [joinPartners,Kind.outer,List.filterMap_map,Function.comp_def]

theorem right_multiplicity [BEq β] [LawfulBEq β] (kind : Kind) (hit : α → β → Bool)
    (xs : List α) (ys : List β) (y : β) :
    (rightContributions kind hit xs ys).count y =
      if kind == .semi || kind == .anti then 0 else
        (xs.filter fun x => hit x y).length * ys.count y := by
  unfold rightContributions
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.count_append,partner_values,ih,List.filter_cons]
    split
    · simp
    · by_cases hitEq : hit x y = true <;>
        simp [hitEq,List.count_filter,Nat.add_mul,Nat.add_comm]
      exact List.count_eq_zero_of_not_mem (fun h => hitEq (List.mem_filter.mp h).2)

theorem erase_partners (kind : Kind) (f : α → β) (hits : List α) :
    (joinPartners kind hits).map (Option.map f) = joinPartners kind (hits.map f) := by
  cases kind <;> cases hits <;> simp [joinPartners,Kind.outer,List.map_map,Function.comp_def]

theorem indexed_join (kind a b ns ys x) :
    ((joinPartners kind (ys.zipIdx.filter fun y => matchesOn a.names b.names ns x y.1)).map
      (fun y => joined kind b ns x (y.map Prod.fst))) = joinRow kind a b ns ys x := by
  change List.map (joined kind b ns x ∘ Option.map Prod.fst) _ = _
  rw [← List.map_map (f := Option.map Prod.fst) (g := joined kind b ns x),erase_partners]
  have eq := List.filter_map (f := Prod.fst) (p := matchesOn a.names b.names ns x) (l := ys.zipIdx)
  simp at eq
  unfold joinRow
  rw [eq]
  rfl

end DanaCore
