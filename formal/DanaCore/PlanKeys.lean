import DanaCore.ExpansionKeys
import DanaCore.ExecutionSoundness

namespace DanaCore

def keyBag (t : TableTy) (xs : Rows) := typedBag t xs ∧ grainHolds t.names t.grain xs

def keyParents (p : Program) (i : Nat) (bags : Array Rows) :=
  ∀ j t, priorTy p i j = .ok t →
    ∃ q xs, p.plans[j]? = some q ∧ q.ty = t ∧ bags[j]? = some xs ∧ keyBag t xs

def preservesKeys (op : Op) :=
  ∀ p i ctx t inputs bags perms macs ys,
    check p ctx = .ok () → keyParents p i bags → typedBag t ys →
    inferRaw p i op ctx = .ok t →
    evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys →
    grainHolds t.names t.grain ys

theorem join_keys (k a b ns) : preservesKeys (.join k a b ns) := by
  intro p i ctx t inputs bags perms macs ys _ prior typed check run
  simp only [inferRaw] at check
  obtain ⟨_,ha,check⟩ := ok_bind check
  obtain ⟨_,hb,check⟩ := ok_bind check
  obtain ⟨u,xs,hu,rfl,hx,tx,gx⟩ := prior a _ ha
  obtain ⟨v,zs,hv,rfl,hz,tz,gz⟩ := prior b _ hb
  simp only [evalPlan,hu,hv,hx,hz] at run
  cases run
  exact join_grain _ _ _ _ _ _ _ check typed.1 tx tz gx gz

theorem labels_unique {t : TableTy} {ns d} (ok : t.labels ns = .ok d) : ns.Nodup := by
  unfold TableTy.labels at ok
  obtain ⟨_,req,_⟩ := ok_bind ok
  simpa [require] using req

theorem retained_group {ns more rows} (valid : grainHolds (ns ++ more) ⟨[ns],ns.isEmpty⟩ rows) :
    grainHolds (ns ++ more) ⟨[ns].filter (subsetNames · ns),ns.isEmpty⟩ rows :=
  ⟨valid.1,fun k h => valid.2 k (List.mem_filter.mp h).1⟩

theorem summary_keys (j ns aggs) : preservesKeys (.summarize j ns aggs) := by
  intro p i ctx t inputs bags perms macs ys _ prior typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,_⟩ := prior j _ h
  unfold summaryType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨keys,found,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  have unique := typed.1
  have names := (lookup_all _ _ _ found).1
  simp only [retain,TableTy.names,List.map_append,List.map_map,Function.comp_def] at unique ⊢
  change (keys.map Field.name ++ aggs.map Prod.fst).Nodup at unique
  rw [names] at unique
  change grainHolds (keys.map Field.name ++ aggs.map Prod.fst) _ ys
  rw [names]
  exact retained_group (summary_grain _ _ _ _ _ _ _ tx found unique run)

theorem wider_keys (j n v cols) : preservesKeys (.wider j n v cols) := by
  intro p i ctx t inputs bags perms macs ys _ prior typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,_⟩ := prior j _ h
  unfold widerType at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  have unique := typed.1
  simp [retain,TableTy.names,Function.comp_def] at unique ⊢
  have valid := wider_grain q.ty n v cols xs ys tx
    (by simpa [TableTy.names,List.filter_map,Function.comp_def] using unique) run
  simpa [TableTy.names,List.filter_map,Function.comp_def] using retained_group valid

theorem longer_keys (j cols n v) : preservesKeys (.longer j cols n v) := by
  intro p i ctx t inputs bags perms macs ys _ prior typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,gx⟩ := prior j _ h
  unfold longerType at check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  cases run
  have unique := typed.1
  have diff : cols.Nodup := by apply labels_unique; assumption
  have valid := longer_grain q.ty cols n v xs tx gx diff
    (by simpa [retain,TableTy.names,List.filter_map,Function.comp_def] using unique)
  simpa [retain,TableTy.names,List.filter_map,Function.comp_def] using valid

theorem window_keys (j ns os ws) : preservesKeys (.window j ns os ws) := by
  intro p i ctx t inputs bags perms macs ys _ prior typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,gx⟩ := prior j _ h
  unfold windowType at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  simp only [TableTy.names,List.map_append]
  apply window_grain q.ty ns os ws xs ys _ tx gx _ run
  intro y hy
  simpa [TableTy.names] using row_width (typed.2 y hy)

end DanaCore

namespace DanaCore

theorem select_keys (j ns) : preservesKeys (.select j ns) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,gx⟩ := prior j _ h
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,labels,check⟩ := ok_bind check
  obtain ⟨fs,found,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  cases run
  obtain ⟨_,labels,_⟩ := ok_bind labels
  have names := (lookup_all _ _ _ found).1
  simp only [retain,TableTy.names,List.map_map,Function.comp_def]
  change grainHolds (fs.map Field.name) _ (xs.map (project q.ty.names (fs.map Field.name)))
  rw [names]
  exact projected_grain (fun x hx => row_width (tx.2 x hx)) (label_names labels) gx

theorem drop_keys (j ns) : preservesKeys (.drop j ns) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,gx⟩ := prior j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  cases run
  rw [retain_names]
  apply projected_grain (fun x hx => row_width (tx.2 x hx)) _ gx
  intro n hn
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
  exact List.mem_map.mpr ⟨f,(List.mem_filter.mp hf).1,rfl⟩

theorem rename_keys (j pairs) : preservesKeys (.rename j pairs) := by
  intro p i ctx t inputs bags perms macs ys _ prior typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,_,rfl,hx,tx,gx⟩ := prior j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hx] at run
  cases run
  have unique := typed.1
  let f := fun n => ((pairs.find? (·.2 == n)).map Prod.fst).getD n
  simpa [TableTy.names,Function.comp_def,f] using
    renamed_grain q.ty ys f tx gx (by simpa [TableTy.names,Function.comp_def,f] using unique)

theorem limit_keys (j n) : preservesKeys (.limit j n) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,_,rfl,hx,_,gx⟩ := prior j _ h
  cases check
  simp only [evalPlan,hx] at run
  cases run
  have keep := selected_grain (selected_sublist (List.take_sublist n xs)) gx
  refine ⟨?_,keep.2⟩
  simp
  intro h
  rcases h with h|h
  · simpa using keep.1 h
  · omega

theorem distinct_keys (j) : preservesKeys (.distinct j) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,_,rfl,hx,tx,gx⟩ := prior j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hx] at run
  cases run
  refine Eq.mpr (congrArg (fun names => grainHolds names _ _) ?_)
    (distinct_grain (fun x hx => row_width (tx.2 x hx)) tx.1 gx)
  rw [TableTy.names,List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

theorem dedupe_keys (j ns) : preservesKeys (.dedupe j ns) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,_,gx⟩ := prior j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  cases run
  refine Eq.mpr (congrArg (fun names => grainHolds names _ _) ?_) (deduped_grain ns gx)
  rw [TableTy.names,List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

theorem selection_keys (op j) (parent : selectionParent op = some j)
    (same : ∀ p i ctx t, inferRaw p i op ctx = .ok t →
      ∃ a, priorTy p i j = .ok a ∧ t.names = a.names ∧ t.grain = a.grain) : preservesKeys op := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  obtain ⟨_,h,names,grain⟩ := same _ _ _ _ check
  obtain ⟨_,xs,_,_,hx,_,gx⟩ := prior j _ h
  rw [names,grain]
  exact selected_grain (evaluated_selection _ _ _ _ _ _ _ _ _ _ _ parent hx run) gx

theorem where_keys (j e) : preservesKeys (.where j e) := by
  apply selection_keys _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact ⟨_,h,rfl,rfl⟩

theorem sort_keys (j os) : preservesKeys (.sort j os) := by
  apply selection_keys _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact ⟨_,h,rfl,rfl⟩

theorem union_keys (a b) : preservesKeys (.union a b) := by
  intro p i ctx t inputs bags perms macs ys _ _ _ check _
  simp only [inferRaw] at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp [grainHolds]

end DanaCore
