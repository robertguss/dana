import DanaCore.Lineage

namespace DanaCore

theorem projected_groups {α : Type} {g : ColGrain} {xs : List α} {lineage} (valid : carries g xs lineage)
    (key : α → List Value) (keys : Rows) (unique : keys.Nodup) (keep : α → Bool) :
    carries g keys (fun k => ((xs.filter (fun x => key x == k)).filter keep).flatMap lineage) := by
  have eq (k) : (xs.filter (fun x => key x == k)).filter keep =
      (xs.filter keep).filter (fun x => key x == k) := by
    simp only [List.filter_filter]
    congr 1
    funext x
    exact Bool.and_comm _ _
  simp only [eq]
  refine ⟨?_,fun u => regroup_bound u lineage key keys unique (xs.filter keep)
    (Nat.le_trans (subbag_bound u lineage List.filter_sublist) (valid.2 u))⟩
  intro k _ u hu
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hu
  exact valid.1 x (List.mem_filter.mp (List.mem_filter.mp hx).1).1 u h

theorem indexed_group_field {g : ColGrain} {rows : Rows} {lineage}
    (valid : carries g rows.zipIdx lineage) (names ns) :
    carries g (indexedPartitions names ns rows) (fun group => group.2.flatMap lineage) := by
  refine ⟨?_,?_⟩
  · intro group mem u hu
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hu
    exact valid.1 x (List.mem_filter.mp hx).1 u h
  · intro u
    exact summary_contributors u names ns rows (fun _ => true) lineage (valid.2 u)

theorem named_lookup {xs : List (String × α)} (unique : (xs.map Prod.fst).Nodup)
    {n v} (mem : (n,v) ∈ xs) : xs.lookup n = some v := by
  induction xs with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨k,x⟩ := pair
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with eq|h
    · cases eq; simp
    · have ne : n ≠ k := fun eq => fresh (List.mem_map.mpr ⟨(n,v),h,eq⟩)
      simpa [List.lookup,beq_eq_false_iff_ne.mpr ne] using ih tail h

theorem no_named {xs : List (String × α)} {n} (absent : n ∉ xs.map Prod.fst) : xs.lookup n = none := by
  apply List.lookup_eq_none_iff.mpr
  intro pair h
  exact bne_iff_ne.mpr (fun eq => absent (List.mem_map.mpr ⟨pair,h,eq.symm⟩))

theorem summary_lineage (b : AnnotatedBag) (reads j ns aggs out ys)
    (good : b.good) (unique : out.names.Nodup)
    (check : summaryType b.ty reads j ns aggs = .ok out) (run : summarize b.ty ns aggs b.rows = .ok ys) :
    currentFields out.fields ys (groupDeps b j ns aggs) := by
  unfold summaryType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨keys,lookup,check⟩ := ok_bind check
  obtain ⟨_,allowed,check⟩ := ok_bind check
  cases check
  simp [require] at allowed
  unfold summarize at run
  obtain ⟨_,_,run⟩ := ok_bind run
  have size : ys.length = (indexedPartitions b.ty.names ns b.rows).length := by
    simpa [partitions,indexedPartitions] using mapped_size run
  simp only [TableTy.names,retain,List.map_map,List.map_append,Function.comp_def] at unique
  change (keys.map Field.name ++ aggs.map Prod.fst).Nodup at unique
  obtain ⟨_,distinct,separate⟩ := List.nodup_append.mp unique
  apply retained_current
  intro f hf active
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have found := (lookup_all _ _ _ lookup).2 x hx
    unfold TableTy.lookup at found
    split at found <;> try contradiction
    rename_i hit
    cases found
    have absent : x.name ∉ aggs.map Prod.fst := fun h =>
      separate _ (List.mem_map_of_mem hx) _ h rfl
    simp only [groupDeps,no_named absent]
    exact reindex_carries size (indexed_group_field (good.1 _ _ hit active) _ _)
  · obtain ⟨⟨n,a⟩,ha,rfl⟩ := List.mem_map.mp h
    have ok := allowed n a ha
    have checked : a.checkedType b.ty = .ok a.output := by
      unfold Agg.checkedType at ok ⊢
      split at ok <;> try contradiction
      rename_i h
      rw [ite_eq_left h]
    have sensitive : a.sensitive := by cases a <;> simp [summaryField,Agg.sensitive] at active ⊢
    simp only [groupDeps,summaryField,named_lookup distinct ha]
    apply reindex_carries size
    exact grouped_current good.1 good.2 reads j ns a _ checked sensitive

theorem wider_lineage (b : AnnotatedBag) (n v cols out ys)
    (typed : typedBag b.ty b.rows) (good : b.good) (unique : out.names.Nodup)
    (check : widerType b.ty n v cols = .ok out) (run : wider b.ty n v cols b.rows = .ok ys) :
    currentFields out.fields ys (widerDeps b n v cols) := by
  unfold widerType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨value,found,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  unfold wider at run
  repeat obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  simp [TableTy.names,retain,Function.comp_def] at unique
  apply retained_current
  intro f hf active
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have absent : x.name ∉ cols := by
      intro mem
      exact (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem hx) _ mem rfl
    simp only [widerDeps,show cols.contains x.name = false by simp [absent],Bool.false_eq_true,ite_false]
    apply reindex_carries (by simp)
    have valid := field_current typed good (List.mem_filter.mp hx).1 active
    let key := project b.ty.names (b.ty.names.filter (fun x => x != n && x != v))
    simpa using projected_groups valid (fun x => key x.1) _ (first_keys id (b.rows.map key)) (fun _ => true)
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    unfold TableTy.lookup at found
    split at found <;> try contradiction
    rename_i hit
    cases found
    simp only [widerDeps,List.contains_iff_mem.mpr hc,ite_true]
    apply reindex_carries (by simp)
    exact projected_groups (good.1 _ _ hit active) _ _ (by simpa using first_keys id _) _

end DanaCore
