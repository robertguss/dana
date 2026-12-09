import DanaCore.GroupedLineage

namespace DanaCore

theorem match_members {kind a b ns xs ys x partner}
    (mem : (x,partner) ∈ matchRows kind a b ns xs ys) :
    x ∈ xs.zipIdx ∧ ∀ y, partner = some y →
      y ∈ ys.zipIdx ∧ matchesOn a.names b.names ns x.1 y.1 := by
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp h
  cases eq
  refine ⟨hu,?_⟩
  rintro y rfl
  have hit := (List.mem_filterMap (f := id)).mpr ⟨some y,hv,rfl⟩
  rw [partner_values] at hit
  split at hit <;> try contradiction
  exact List.mem_filter.mp hit

theorem left_carries {a b : AnnotatedBag} {kind ns g lineage}
    (right : keyBag b.ty b.rows) (safe : kind = .semi ∨ kind = .anti ∨ b.ty.grain.covers ns)
    (valid : carries g a.rows.zipIdx lineage) :
    carries g (matchRows kind a.ty b.ty ns a.rows b.rows) (fromLeft lineage) := by
  refine ⟨?_,fun u => Nat.le_trans (left_inherited u _ _ _ _ _ _ _ right safe) (valid.2 u)⟩
  rintro ⟨x,y⟩ h
  exact valid.1 x (match_members h).1

theorem right_carries {a b : AnnotatedBag} {kind ns g lineage}
    (left : keyBag a.ty a.rows) (safe : a.ty.grain.covers ns)
    (valid : carries g b.rows.zipIdx lineage) :
    carries g (matchRows kind a.ty b.ty ns a.rows b.rows) (fromRight lineage) := by
  refine ⟨?_,fun u => Nat.le_trans (right_inherited u _ _ _ _ _ _ _ left (.inr (.inr safe))) (valid.2 u)⟩
  rintro ⟨x,_|y⟩ h
  · simp [fromRight]
  · exact valid.1 y ((match_members h).2 y rfl).1

theorem fan_inactive (g : ColGrain) : g.fan.risk ≠ .current := by
  cases h : g.risk <;> simp [ColGrain.fan,h,worst]

theorem left_active {a b : TableTy} {shift : Nat} {ns f} (_mem : f ∈ a.fields) (names : ns ⊆ b.names)
    (unique : b.names.Nodup)
    (active : (leftJoinField b shift ns (a.grain.covers ns) (b.grain.covers ns) f).grain.risk = .current) :
    b.grain.covers ns ∧ f.grain.risk = .current ∧
      ∀ o ∈ f.grain.origins, ∃ v ∈ (leftJoinField b shift ns (a.grain.covers ns) (b.grain.covers ns) f).grain.origins,
        v.plan = o.plan := by
  unfold leftJoinField at *
  by_cases h : ns.contains f.name = true
  · obtain ⟨other,hm,eq⟩ := List.mem_map.mp (names (List.contains_iff_mem.mp h))
    have lookup := unique_lookup b unique other hm
    rw [eq] at lookup
    rw [ite_eq_left h,lookup] at active ⊢
    cases ha : a.grain.covers ns <;> simp only [ha,Bool.false_eq_true,ite_false,ite_true] at active ⊢
    · exact False.elim (fan_inactive _ active)
    have left := (current_worst active).1
    cases hb : b.grain.covers ns <;> simp only [hb,Bool.false_eq_true,ite_false,ite_true] at left ⊢
    · exact False.elim (fan_inactive _ left)
    refine ⟨True.intro,left,fun o ho => ⟨o,?_,rfl⟩⟩
    exact List.mem_mergeSort.mpr (List.mem_eraseDups.mpr (List.mem_append_left _ ho))
  · rw [ite_eq_right h] at active ⊢
    cases hb : b.grain.covers ns <;> simp only [hb,Bool.false_eq_true,ite_false,ite_true] at active ⊢
    · exact False.elim (fan_inactive _ active)
    exact ⟨True.intro,active,fun o ho => ⟨o,ho,rfl⟩⟩

theorem canonicalize_current {fs : List Field} {rows : Rows} {deps : Dependencies}
    (valid : ∀ f ∈ fs, f.grain.risk = .current → carries f.grain rows.zipIdx (deps f.name)) :
    currentFields (canonicalizeFields fs) rows deps := by
  apply current_of_members
  intro f hf active
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  apply carries_origins (valid x hx active)
  intro o ho
  exact ⟨_,mem_canonicalizeField_origins.mpr ⟨o,ho,rfl⟩,rfl⟩

theorem join_lineage (a b : AnnotatedBag) (kind ns out)
    (left : keyBag a.ty a.rows) (right : keyBag b.ty b.rows) (ga : a.good) (gb : b.good)
    (check : joinType kind a.ty b.ty ns = .ok out) (unique : out.names.Nodup) :
    currentFields out.fields (a.rows.flatMap (joinRow kind a.ty b.ty ns b.rows)) (joinDeps a b kind ns) := by
  have size := (congrArg List.length (match_erase kind a.ty b.ty ns a.rows b.rows)).symm
  rw [List.length_map] at size
  unfold joinType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,labels,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  apply canonicalize_current
  intro f hf active
  simp only [joinDeps]
  apply reindex_carries size
  unfold joinFields at hf
  split at hf
  · rename_i existence
    have mem : f.name ∈ a.ty.names := List.mem_map_of_mem hf
    rw [ite_eq_left (List.contains_iff_mem.mpr mem)]
    simp at existence
    exact left_carries right (existence.imp_right Or.inl) (field_current left.1 ga hf active)
  rename_i ordinary
  simp at ordinary
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have name (l r) : (leftJoinField b.ty (nextStream a.ty) ns l r x).name = x.name := by
      cases h : ns.contains x.name <;> cases g : b.ty.lookup x.name <;> simp only [Bool.false_eq_true,ite_false,ite_true,leftJoinField,h,g]
    rw [name,ite_eq_left (List.contains_iff_mem.mpr (show x.name ∈ a.ty.names from List.mem_map_of_mem hx))]
    obtain ⟨safe,old,sub⟩ := left_active hx (label_names labels) right.1.1 active
    exact carries_origins (left_carries right (.inr (.inr safe)) (field_current left.1 ga hx old)) sub
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have fresh : x.name ∉ a.ty.names := by
      simp only [TableTy.names,canonicalizeFields_names,join_names ordinary] at unique
      have mem : x.name ∈ extraNames b.ty ns := by
        simpa [extraNames,TableTy.names,List.filter_map,Function.comp_def] using
          (List.mem_map_of_mem (f := Field.name) hx)
      exact fun h => (List.nodup_append.mp unique).2.2 _ h _ mem rfl
    simp only [rightJoinField,show a.ty.names.contains x.name = false by simp [fresh],Bool.false_eq_true,ite_false] at active ⊢
    cases safe : a.ty.grain.covers ns <;> simp only [safe,Bool.false_eq_true,ite_false,ite_true] at active ⊢
    · exact False.elim (fan_inactive _ active)
    apply carries_origins (right_carries left safe (field_current right.1 gb (List.mem_filter.mp hx).1 active))
    intro o ho
    exact ⟨_,mem_shiftOrigins.mpr ⟨o,ho,rfl⟩,rfl⟩

end DanaCore
