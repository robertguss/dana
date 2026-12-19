import DanaCore.OperandLineage

namespace DanaCore

def atRow (xs : List α) (lineage : α → Lineage) (r : IndexedRow) :=
  (xs[r.2]?.map lineage).getD []

theorem reindexed {xs : List α} {rows : Rows} (size : rows.length = xs.length) (lineage : α → Lineage) :
    rows.zipIdx.map (atRow xs lineage) = xs.map lineage := by
  apply List.ext_getElem (by simp [size])
  intro i _ hi
  have h : i < xs.length := by simpa using hi
  simp [atRow,List.getElem?_eq_getElem h]

theorem reindex_carries {xs : List α} {rows : Rows} {lineage g}
    (size : rows.length = xs.length) (valid : carries g xs lineage) :
    carries g rows.zipIdx (atRow xs lineage) := by
  refine ⟨?_,?_⟩
  · intro r hr u hu
    have mem := List.mem_map_of_mem (f := atRow xs lineage) hr
    rw [reindexed size] at mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    rw [← eq] at hu
    exact valid.1 x hx u hu
  · intro u
    have eq := congrArg (List.map (List.count u)) (reindexed size lineage)
    simp only [List.map_map,Function.comp_def] at eq
    unfold multiplicity
    rw [eq]
    exact valid.2 u

def usesInput (t : TableTy) (a : Agg) (r : IndexedRow) : Bool :=
  match argument t.names r.1 a.arg with
  | .ok v => contributesValue a v
  | .error _ => false

def materialized (j : Nat) (deps : Dependencies) (arg : Option Expr) (r : IndexedRow) : Lineage :=
  match arg with
  | none => baseOccurrence j r
  | some e => if e.grain.origins.isEmpty then baseOccurrence j r else expressionLineage deps r e

theorem tableOrigins_mem_self (t : TableTy) (reads : List Nat) (i : Nat) :
    Origin.mk i 0 [] ∈ tableOrigins t reads i := by
  unfold tableOrigins
  exact mem_orderedOrigins.mpr List.mem_cons_self

theorem fresh_carries (j) (rows : Rows) : carries ⟨.current,[⟨j,0,[]⟩]⟩ rows.zipIdx (baseOccurrence j) := by
  refine ⟨?_,fun u => (fresh_current u j 0 rows).1⟩
  simp [baseOccurrence]

theorem fresh_table_carries (t : TableTy) (reads : List Nat) (j : Nat) (rows : Rows) :
    carries ⟨.current,tableOrigins t reads j⟩ rows.zipIdx (baseOccurrence j) := by
  refine ⟨?_,fun u => (fresh_current u j 0 rows).1⟩
  intro r _ u hu
  simp only [baseOccurrence,List.mem_singleton] at hu
  subst hu
  exact ⟨⟨j,0,[]⟩,tableOrigins_mem_self t reads j,rfl⟩

theorem materialized_current {t : TableTy} {rows deps}
    (fields : currentFields t.fields rows deps) (aligned : alignedFields t.fields rows deps)
    (reads j arg) (valid : ∀ e, arg = some e → validExpr t.fields e ∧ e.grain.risk = .current) :
    carries ⟨.current,measureOrigins t reads j arg⟩ rows.zipIdx (materialized j deps arg) := by
  cases arg with
  | none => exact fresh_table_carries t reads j rows
  | some e =>
    obtain ⟨ok,active⟩ := valid e rfl
    by_cases h : e.grain.origins.isEmpty
    · simpa [measureOrigins,show materialized j deps (some e) = baseOccurrence j by funext r; simp [materialized,h],h] using fresh_table_carries t reads j rows
    · have proof := expression_current fields aligned e ok active
      simpa [carries,measureOrigins,show materialized j deps (some e) = (fun r => expressionLineage deps r e) by funext r; simp [materialized,h],h] using proof

def Agg.sensitive : Agg → Bool
  | .countDistinct _ | .min _ | .max _ => false
  | _ => true

theorem checked_measure {a t ty} (ok : Agg.checkedType a t = .ok ty) (sensitive : a.sensitive) :
    ∀ e, a.measureArg = some e → validExpr t.fields e ∧ e.grain.risk = .current := by
  unfold Agg.checkedType at ok
  split at ok <;> try contradiction
  rename_i h
  cases a <;> simp [Agg.sensitive,Agg.allowed,Agg.measureArg,Agg.arg] at h sensitive ⊢ <;> grind

def groupLineage (t : TableTy) (j : Nat) (deps : Dependencies) (a : Agg)
    (group : List Value × List IndexedRow) : Lineage :=
  group.2.flatMap (contributes (usesInput t a) (materialized j deps a.measureArg))

theorem grouped_current {t : TableTy} {rows deps}
    (fields : currentFields t.fields rows deps) (aligned : alignedFields t.fields rows deps)
    (reads j ns a ty) (ok : Agg.checkedType a t = .ok ty) (sensitive : a.sensitive) :
    carries ⟨.current,measureOrigins t reads j a.measureArg⟩ (indexedPartitions t.names ns rows)
      (groupLineage t j deps a) := by
  have valid := materialized_current fields aligned reads j a.measureArg (checked_measure ok sensitive)
  refine ⟨?_,fun u => summary_contributors u _ _ _ _ _ (valid.2 u)⟩
  intro g hg u hu
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  obtain ⟨r,hr,hu⟩ := List.mem_flatMap.mp hu
  unfold contributes at hu
  split at hu <;> try contradiction
  exact valid.1 r (List.mem_filter.mp hr).1 u hu

theorem individual_mass {xs : List α} {lineage : α → Lineage} {u x}
    (bound : multiplicity u lineage xs ≤ 1) (mem : x ∈ xs) : (lineage x).count u ≤ 1 := by
  have sub : [x].Sublist xs := by simpa using mem
  simpa [multiplicity] using Nat.le_trans (subbag_bound u lineage sub) bound

theorem group_bound {t : TableTy} {rows deps}
    (fields : currentFields t.fields rows deps) (aligned : alignedFields t.fields rows deps)
    (j ns a ty) (ok : Agg.checkedType a t = .ok ty) (sensitive : a.sensitive)
    (g) (mem : g ∈ indexedPartitions t.names ns rows) (u) :
    multiplicity u (contributes (usesInput t a) (materialized j deps a.measureArg)) g.2 ≤ 1 := by
  rw [multiplicity_flatten]
  exact individual_mass (lineage := groupLineage t j deps a) ((grouped_current fields aligned [] j ns a ty ok sensitive).2 u) mem

def actualFrame (t : TableTy) (ns : List String) (os : List Order) (rows : Rows)
    (r : IndexedRow) (width : Option Nat) :=
  let sorted := windowOrder t ns os rows r.1
  let stop := sorted.findIdx (·.2 == r.2) + 1
  (sorted.take stop).drop (stop - width.getD stop)

theorem frame_bound {t : TableTy} {rows deps}
    (fields : currentFields t.fields rows deps) (aligned : alignedFields t.fields rows deps)
    (j ns os a ty) (ok : Agg.checkedType a t = .ok ty) (sensitive : a.sensitive)
    (r width u) :
    multiplicity u (materialized j deps a.measureArg) ((actualFrame t ns os rows r width).filter (usesInput t a)) ≤ 1 :=
  window_bound _ _ _ _ _ _ _ _ ((materialized_current fields aligned [] j a.measureArg (checked_measure ok sensitive)).2 u)

end DanaCore
