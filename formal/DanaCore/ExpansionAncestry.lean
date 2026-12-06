import DanaCore.ColumnAncestry

namespace DanaCore

theorem alias_deps {b : AnnotatedBag} {i xs n m}
    (valid : ∀ z ∈ xs, validExpr b.ty.fields z.2 = true)
    (origin : ∃ f, b.ty.fields.find? (·.name == m) = some f ∧ f.grain.origins ≠ [])
    (alias : xs.lookup n = none ∧ m = n ∨
      ∃ t l f g, xs.lookup n = some (.e t l f g (.field m))) :
    assignedDeps b i xs n = atRow b.rows.zipIdx (b.deps m) := by
  rcases alias with ⟨h,rfl⟩|⟨t,l,f,g,h⟩
  · simp [assignedDeps,h]
  have mem : (n,Expr.e t l f g (.field m)) ∈ xs := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]
  obtain ⟨field,found,nonempty⟩ := origin
  have ann := (child_checks (valid _ mem)).1
  simp [annotations,found] at ann
  obtain ⟨_,_,rfl⟩ := ann
  by_cases eq : m = n
  · simp [assignedDeps,h,identityAssignment,eq]
  simp [assignedDeps,h,identityAssignment,eq]
  congr 1
  funext r
  simp [materialized,Expr.grain,nonempty,expressionLineage,fieldRef]

theorem derive_anchor (j xs) : preservesAnchor (.derive j xs) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents _ check run _ _ next path
  simp only [recoveryParent] at next
  split at next <;> try contradiction
  rename_i intact
  have link : j' = j ∧ k = key ∧ (xs.lookup n = none ∧ m = n ∨
      ∃ t l f g, xs.lookup n = some (.e t l f g (.field m))) := by
    split at next <;> try contradiction
    · cases next; exact ⟨rfl,rfl,.inl ⟨by assumption,rfl⟩⟩
    · cases next; exact ⟨rfl,rfl,.inr ⟨_,_,_,_,by assumption⟩⟩
  obtain ⟨rfl,rfl,alias⟩ := link
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,plan,rfl,_,_,_⟩ := parents j' _ h
  obtain ⟨ty,lookup,tx,keep,origin,anchor⟩ := parent_anchor parents h path
  rw [← ty] at check
  unfold deriveType at check
  obtain ⟨_,valid,check⟩ := ok_bind check
  obtain ⟨_,fields,check⟩ := ok_bind check
  cases check
  simp [require] at valid
  simp only [evalPlan,plan,lookup,← ty,retain_names] at run
  obtain ⟨_,e,run⟩ := ok_bind run
  cases e
  obtain ⟨_,e,run⟩ := ok_bind run
  cases e
  apply rowwise_anchor anchor run (alias_deps (fun z hz => valid.2.2 z.1 z.2 hz) origin alias)
  intro x hx y eval s hs
  obtain ⟨_,values,eval⟩ := ok_bind eval
  cases eval
  dsimp only
  rw [retain_names]
  exact derived_lookup (tx.2 x hx) (fun z hz => valid.2.2 z.1 z.2 hz) fields values (keep hs)
    (List.all_eq_true.mp intact s hs)

theorem longer_anchor (j cols name value) : preservesAnchor (.longer j cols name value) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents _ check run _ _ next path
  simp only [recoveryParent] at next
  split at next <;> try contradiction
  rename_i safe
  cases next
  simp at safe
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,plan,rfl,_,_,_⟩ := parents j _ h
  obtain ⟨ty,lookup,tx,keep,_,anchor⟩ := parent_anchor parents h path
  rw [← ty] at check
  unfold longerType at check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup,← ty] at run
  cases run
  let b := prior j
  let kept := b.ty.names.filter (!cols.contains ·)
  let copies := b.rows.zipIdx.flatMap fun x => cols.map (x,·)
  let render := fun z : IndexedRow × String =>
    project b.ty.names kept z.1.1 ++ [stackedName z.2] ++ project b.ty.names [z.2] z.1.1
  have erase : copies.map render = longer b.ty cols b.rows := by
    unfold copies longer
    rw [List.map_flatMap]
    have eq : b.rows.zipIdx.map Prod.fst = b.rows := by simp
    conv => rhs; rw [← eq]
    rw [List.flatMap_map]
    simp [Function.comp_def,render,kept,stackedName]
  have source : ∀ z ∈ copies, z.1 ∈ b.rows.zipIdx := by
    intro z hz
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact hx
  apply projected_anchor anchor render erase (fun z => some z.1)
  · simp [planDeps,longerDeps,safe.1.1,safe.1.2,copies,b]
  · intro z hz x eq; cases eq; exact source z hz
  intro z hz x ex w hw y ey agree m hm
  cases ex; cases ey
  have mem : m ∈ kept := List.mem_filter.mpr ⟨keep hm,by simp [safe.2 m hm]⟩
  have same (u) (hu : u ∈ copies) :
      ((kept ++ [name,value]).zip (render u)).lookup m = (b.ty.names.zip u.1.1).lookup m := by
    have row := tx.2 _ (indexed_mem (source u hu))
    have size : (project b.ty.names kept u.1.1).length = kept.length := by
      simpa [kept,b,TableTy.names,List.filter_map,Function.comp_def] using
        (filtered_projection _ _ (!cols.contains ·) tx.1 row).1
    unfold render
    rw [List.append_assoc,lookup_prefix size mem]
    exact lookup_project (row_width row) (fun _ h => (List.mem_filter.mp h).1) mem
  simpa [retain,TableTy.names,List.filter_map,Function.comp_def,kept,b] using
    (same z hz).trans ((agree m hm).trans (same w hw).symm)

end DanaCore
