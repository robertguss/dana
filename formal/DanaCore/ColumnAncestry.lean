import DanaCore.Ancestry

namespace DanaCore

theorem indexed_mem {rows : Rows} {x} (h : x ∈ rows.zipIdx) : x.1 ∈ rows := by
  simpa using List.mem_map_of_mem (f := Prod.fst) h

theorem rowwise_anchor {a b d old key n} (h : Anchored a d old key)
    {f : List Value → Except Code (List Value)} (run : a.rows.mapM f = .ok b.rows)
    (deps : b.deps n = atRow a.rows.zipIdx (a.deps old))
    (same : ∀ x ∈ a.rows, ∀ y, f x = .ok y → ∀ m ∈ key,
      (b.ty.names.zip y).lookup m = (a.ty.names.zip x).lookup m) :
    Anchored b d n key := by
  apply inherited_anchor h (fun y x => ∀ m ∈ key,
    (b.ty.names.zip y.1).lookup m = (a.ty.names.zip x.1).lookup m)
  · intro y hy
    obtain ⟨x,hx,idx,out⟩ := indexed_origin (xs := a.rows.zipIdx) (by simp [mapped_size run]) hy
    have found := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hx).2
    have number : x.2 = y.2 := by
      have eq := List.getElem?_eq_some_iff.mp idx
      obtain ⟨_,eq⟩ := eq
      rw [← eq,List.getElem_zipIdx]
      simp
    simp [number] at found
    exact .inr ⟨x,hx,same _ (indexed_mem hx) _ (mapped_index run _ _ _ found out),by simp [deps,atRow,idx]⟩
  · intro y x z w r s agree m hm
    exact (r m hm).trans ((agree m hm).trans (s m hm).symm)

theorem projection_anchor {a b d n key} (h : Anchored a d n key)
    (typed : typedBag a.ty a.rows) (sub : b.ty.names ⊆ a.ty.names) (keep : key ⊆ b.ty.names)
    (run : a.rows.map (project a.ty.names b.ty.names) = b.rows)
    (deps : b.deps n = through a.rows.zipIdx a.deps n) : Anchored b d n key := by
  apply rowwise_anchor h ((pure_map _ _).trans (congrArg Except.ok run)) deps
  intro x hx y eq m hm
  cases eq
  exact lookup_project (row_width (typed.2 x hx)) sub (keep hm)

theorem select_anchor (j ns) : preservesAnchor (.select j ns) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents _ check run _ keep next path
  cases next
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,plan,rfl,_,_,_⟩ := parents j _ h
  obtain ⟨ty,lookup,typed,_,_,anchor⟩ := parent_anchor parents h path
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,labels,check⟩ := ok_bind check
  obtain ⟨_,labels,_⟩ := ok_bind labels
  obtain ⟨_,found,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup] at run
  cases run
  apply projection_anchor anchor typed _ keep (by simp only [ty]) rfl
  dsimp only
  rw [retain_names,ty,TableTy.names,(lookup_all _ _ _ found).1]
  exact label_names labels

theorem drop_anchor (j ns) : preservesAnchor (.drop j ns) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents _ check run _ keep next path
  cases next
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,plan,rfl,_,_,_⟩ := parents j _ h
  obtain ⟨ty,lookup,typed,_,_,anchor⟩ := parent_anchor parents h path
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup] at run
  cases run
  apply projection_anchor anchor typed _ keep (by simp only [ty]) rfl
  dsimp only
  rw [retain_names,ty]
  intro x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (List.mem_filter.mp hf).1

theorem redact_anchor (j ns) : preservesAnchor (.redact j ns) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents _ check run _ _ next path
  simp only [recoveryParent] at next
  split at next <;> try contradiction
  rename_i safe
  cases next
  simp at safe
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,plan,rfl,_,_,_⟩ := parents j _ h
  obtain ⟨ty,lookup,typed,_,_,anchor⟩ := parent_anchor parents h path
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup] at run
  cases run
  let cell := fun (pair : String × Value) =>
    if ns.contains pair.1 then Value.mk ⟨.text,false⟩ (.text "[REDACTED]") else pair.2
  apply rowwise_anchor anchor (pure_map _ (fun x => ((prior j).ty.names.zip x).map cell) |>.trans (by rw [ty]))
  · simp [planDeps,safe.1,through]
  intro x hx y eq m hm
  cases eq
  dsimp only
  rw [retain_names,TableTy.names,List.map_map]
  have names (fs : List Field) :
      (fs.map (fun f => (if ns.contains f.name then Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,[⟨i,[]⟩]⟩ .raw else f).name)) =
      fs.map Field.name := by
    apply List.map_congr_left
    intro f _
    split <;> rfl
  simp only [Function.comp_def,names,← ty]
  apply lookup_cells (row_width (typed.2 x hx)) (pure_map _ cell)
  simp [cell,safe.2 m hm]

theorem pseudo_anchor (j name secret version) : preservesAnchor (.pseudonymize j name secret version) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents _ check run _ _ next path
  simp only [recoveryParent] at next
  split at next <;> try contradiction
  rename_i safe
  cases next
  simp at safe
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨ty,lookup,typed,_,_,anchor⟩ := parent_anchor parents (prior_found h).1 path
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  simp only [evalPlan,(prior_found h).2,lookup,← ty] at run
  change (prior j).rows.mapM (fun r => ((prior j).ty.names.zip r).mapM (pseudonymCell macs name secret version)) = .ok ys at run
  apply rowwise_anchor anchor run rfl
  intro x hx y eq m hm
  have ne : m ≠ name := by rintro rfl; contradiction
  have names (tags) : (((prior j).ty.fields.map (pseudoField name tags)).map Field.name) = (prior j).ty.names := by
    rw [List.map_map]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply,pseudoField]
    split <;> rfl
  dsimp only
  rw [retain_names,TableTy.names,← ty,names]
  apply lookup_cells (row_width (typed.2 x hx)) eq
  simp [pseudonymCell,ne]

  intro v w h; cases h; rfl

theorem rename_anchor (j pairs) : preservesAnchor (.rename j pairs) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents typed check run _ keep next path
  cases next
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨ty,lookup,tx,_,_,anchor⟩ := parent_anchor parents h path
  rw [← ty] at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,labels,check⟩ := ok_bind check
  obtain ⟨_,labels,_⟩ := ok_bind labels
  cases check
  simp only [evalPlan,lookup] at run
  cases run
  have unique : ((prior j).ty.names.map (renamed pairs)).Nodup := by
    simpa [TableTy.names,Function.comp_def,renamed] using typed.1
  apply inherited_anchor anchor (fun y x => y = x ∧ x ∈ (prior j).rows.zipIdx)
  · exact fun y hy => .inr ⟨y,hy,⟨rfl,hy⟩,rfl⟩
  rintro x _ w _ ⟨rfl,hx⟩ ⟨rfl,hw⟩ agree m hm
  have mem : m ∈ (prior j).ty.names.map (renamed pairs) := by
    simpa [TableTy.names,Function.comp_def,renamed] using keep hm
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  have inv := rename_inverse (labels_unique labels) (label_names labels) unique hs
  have old := agree _ (List.mem_map_of_mem hm)
  rw [inv] at old
  have names : (prior j).ty.names.map (renamed pairs) = (prior j).ty.fields.map (fun f => renamed pairs f.name) := by simp [TableTy.names,Function.comp_def]
  simp only [TableTy.names,List.map_map,Function.comp_def]
  unfold renamed at names
  rw [← names]
  erw [lookup_renamed _ (row_width (tx.2 _ (indexed_mem hx))) unique hs,
      lookup_renamed _ (row_width (tx.2 _ (indexed_mem hw))) unique hs,old]

theorem window_anchor (j ns os ws) : preservesAnchor (.window j ns os ws) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents typed check run _ _ next path
  cases next
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,plan,rfl,_,_,_⟩ := parents j _ h
  obtain ⟨ty,lookup,tx,keep,⟨f,found,_⟩,anchor⟩ := parent_anchor parents h path
  rw [← ty] at check
  unfold windowType at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  have unique := typed.1
  simp [TableTy.names,windowField,Function.comp_def] at unique
  have mem : n ∈ (prior j).ty.names := by
    exact List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some found,by have e := List.find?_some found; simpa using e⟩
  have absent : n ∉ ws.map Prod.fst := fun h =>
    (List.nodup_append.mp unique).2.2 _ mem _ h rfl
  simp only [evalPlan,plan,lookup,← ty] at run
  change windowRows _ _ _ _ _ = .ok ys at run
  unfold windowRows at run
  obtain ⟨_,_,run⟩ := ok_bind run
  apply mapped_anchor anchor run some
  · simp only [planDeps,no_named absent,through]; rfl
  · exact fun _ h _ e => Option.some.inj e ▸ h
  rintro ⟨x,r⟩ hx xx ex y hy ⟨w,s⟩ hw ww ew z hz agree m hm
  cases ex; cases ew
  obtain ⟨_,_,hy⟩ := ok_bind hy
  obtain ⟨_,_,hz⟩ := ok_bind hz
  cases hy; cases hz
  simp only [TableTy.names,List.map_append]
  erw [lookup_prefix (row_width (tx.2 _ (indexed_mem hx))) (keep hm),
      lookup_prefix (row_width (tx.2 _ (indexed_mem hw))) (keep hm)]
  exact agree m hm

end DanaCore
