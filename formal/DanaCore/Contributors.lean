import DanaCore.GrainFacts

namespace DanaCore

theorem group_keys_unique (names ns rows) : (groupKeys names ns rows).Nodup := by
  unfold groupKeys
  split
  · simp
  · simpa [keyUnique,List.Nodup] using dedupe_unique id (rows.map (project names ns))

abbrev IndexedRow := List Value × Nat

def indexedPartitions (names ns : List String) (rows : Rows) :=
  (groupKeys names ns rows).map fun k =>
    (k,rows.zipIdx.filter fun r => project names ns r.1 == k)

theorem partitions_erase (names ns rows) :
    (indexedPartitions names ns rows).map (fun g => (g.1,g.2.map Prod.fst)) =
    partitions names ns rows := by
  unfold indexedPartitions partitions
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  have eq := List.filter_map (f := Prod.fst) (p := fun r => project names ns r == k) (l := rows.zipIdx)
  simp at eq
  exact Prod.ext rfl eq.symm

def contributes (present : IndexedRow → Bool) (lineage : IndexedRow → Lineage) (r : IndexedRow) :=
  if present r then lineage r else []

theorem eligible_bound (u : Occurrence) (present : IndexedRow → Bool)
    (lineage : IndexedRow → Lineage) (rows : List IndexedRow) :
    multiplicity u (contributes present lineage) rows ≤ multiplicity u lineage rows := by
  induction rows with
  | nil => simp [multiplicity]
  | cons r rs ih =>
    simp only [multiplicity,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    unfold contributes
    split <;> simp

theorem summary_contributors (u : Occurrence) (names ns rows) (present : IndexedRow → Bool)
    (lineage : IndexedRow → Lineage) (current : multiplicity u lineage rows.zipIdx ≤ 1) :
    multiplicity u (fun g => g.2.flatMap (contributes present lineage))
      (indexedPartitions names ns rows) ≤ 1 := by
  have h := regroup_bound u (contributes present lineage) (fun r => project names ns r.1)
    (groupKeys names ns rows) (group_keys_unique _ _ _) rows.zipIdx
    (Nat.le_trans (eligible_bound _ _ _ _) current)
  simpa only [indexedPartitions,multiplicity,List.map_map,Function.comp_def] using h

def baseOccurrence (domain : Nat) (r : IndexedRow) : Lineage := [⟨domain,r.2⟩]

theorem fresh_current (u : Occurrence) (domain start : Nat) (rows : Rows) :
    multiplicity u (baseOccurrence domain) (rows.zipIdx start) ≤ 1 ∧
    (u.index < start → multiplicity u (baseOccurrence domain) (rows.zipIdx start) = 0) := by
  induction rows generalizing start with
  | nil => simp [multiplicity]
  | cons x xs ih =>
    obtain ⟨bound,prior⟩ := ih (start+1)
    by_cases eq : Occurrence.mk domain start = u
    · subst u
      specialize prior (by simp)
      simp [multiplicity,baseOccurrence] at prior ⊢
      omega
    · simp [multiplicity,baseOccurrence,eq] at bound prior ⊢
      exact ⟨bound,fun lt => prior (by omega)⟩

theorem row_count_bound (u : Occurrence) (domain names ns rows) :
    multiplicity u (fun g => g.2.flatMap (baseOccurrence domain))
      (indexedPartitions names ns rows) ≤ 1 := by
  have h := summary_contributors u names ns rows (fun _ => true) (baseOccurrence domain)
    (fresh_current u domain 0 rows).1
  exact h

end DanaCore
