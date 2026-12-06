import DanaCore.RemainingPlans

namespace DanaCore

theorem inherited_anchor {a b d old key n out} (h : Anchored a d old key)
    (rel : IndexedRow → IndexedRow → Prop)
    (copy : ∀ y ∈ b.rows.zipIdx, b.deps n y = [] ∨
      ∃ x ∈ a.rows.zipIdx, rel y x ∧ b.deps n y = a.deps old x)
    (intact : ∀ y x z w, rel y x → rel z w → agrees a.ty.names key x w → agrees b.ty.names out y z) :
    Anchored b d n out := by
  constructor
  · intro y hy u hu
    rcases copy y hy with empty|⟨x,hx,_,eq⟩
    · simp [empty] at hu
    exact h.source x hx u (eq ▸ hu)
  · intro y hy u
    rcases copy y hy with empty|⟨x,hx,_,eq⟩
    · simp [empty]
    rw [eq]
    exact h.single x hx u
  · intro y hy z hz u hu hv
    rcases copy y hy with empty|⟨x,hx,r,eq⟩
    · simp [empty] at hu
    rcases copy z hz with empty|⟨w,hw,s,other⟩
    · simp [empty] at hv
    exact intact y x z w r s (h.stable x hx w hw u (eq ▸ hu) (other ▸ hv))

theorem indexed_origin {xs : List α} {rows : Rows} (size : rows.length = xs.length)
    {y} (mem : y ∈ rows.zipIdx) :
    ∃ x ∈ xs, xs[y.2]? = some x ∧ rows[y.2]? = some y.1 := by
  obtain ⟨r,i⟩ := y
  have found : rows[i]? = some r := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp mem).2
  have lt : i < xs.length := size ▸ (List.getElem?_eq_some_iff.mp found).choose
  exact ⟨xs[i],List.getElem_mem lt,List.getElem?_eq_getElem lt,found⟩

theorem mapped_anchor {α : Type} {a b d old key n out} (h : Anchored a d old key)
    {xs : List α} {compute : α → Except Code (List Value)}
    (run : xs.mapM compute = .ok b.rows) (parent : α → Option IndexedRow)
    (deps : b.deps n = atRow xs (fun t => ((parent t).map (a.deps old)).getD []))
    (source : ∀ t ∈ xs, ∀ x, parent t = some x → x ∈ a.rows.zipIdx)
    (intact : ∀ t ∈ xs, ∀ x, parent t = some x → ∀ y, compute t = .ok y →
      ∀ s ∈ xs, ∀ w, parent s = some w → ∀ z, compute s = .ok z →
      agrees a.ty.names key x w → ∀ m ∈ out, (b.ty.names.zip y).lookup m = (b.ty.names.zip z).lookup m) :
    Anchored b d n out := by
  apply inherited_anchor h (fun y x => ∃ t ∈ xs, parent t = some x ∧ compute t = .ok y.1)
  · intro y hy
    obtain ⟨t,ht,hx,found⟩ := indexed_origin (mapped_size run) hy
    rw [deps,atRow,hx]
    cases hp : parent t with
    | none => simp [hp]
    | some x => exact .inr ⟨x,source t ht x hp,⟨t,ht,hp,mapped_index run _ _ _ hx found⟩,by simp [hp]⟩
  · rintro y x z w ⟨t,ht,hp,hy⟩ ⟨s,hs,hq,hz⟩
    exact intact t ht x hp y.1 hy s hs w hq z.1 hz

theorem projected_anchor {α : Type} {a b d old key n out} (h : Anchored a d old key)
    {xs : List α} (render : α → List Value) (eq : xs.map render = b.rows)
    (parent : α → Option IndexedRow)
    (deps : b.deps n = atRow xs (fun t => ((parent t).map (a.deps old)).getD []))
    (source : ∀ t ∈ xs, ∀ x, parent t = some x → x ∈ a.rows.zipIdx)
    (intact : ∀ t ∈ xs, ∀ x, parent t = some x →
      ∀ s ∈ xs, ∀ w, parent s = some w →
      agrees a.ty.names key x w → ∀ m ∈ out,
        (b.ty.names.zip (render t)).lookup m = (b.ty.names.zip (render s)).lookup m) :
    Anchored b d n out := by
  apply mapped_anchor h ((pure_map xs render).trans (congrArg Except.ok eq)) parent deps source
  rintro t ht x hx y hy s hs w hw z hz
  cases hy
  cases hz
  exact intact t ht x hx s hs w hw

theorem unchanged_anchor {a b d n key} (h : Anchored a d n key)
    {xs : List IndexedRow} (eq : xs.map Prod.fst = b.rows) (sub : selected a.rows.zipIdx xs)
    (names : b.ty.names = a.ty.names) (deps : b.deps n = atRow xs (a.deps n)) :
    Anchored b d n key := by
  apply projected_anchor h _ eq some deps
  · rintro x hx _ eq; cases eq
    obtain ⟨_,keep,perm⟩ := sub
    exact keep.subset (perm.mem_iff.mpr hx)
  · rintro x _ _ e y _ _ f same; cases e; cases f
    rw [names]
    exact same

theorem path_info {p d fuel i n key q} (plan : p.plans[i]? = some q)
    (path : certifiedPath p d (fuel+1) i n key) :
    key ⊆ q.ty.names ∧ (∃ f, q.ty.fields.find? (·.name == n) = some f ∧ f.grain.origins ≠ []) ∧
    ((∃ j, q.op = .read j .ok ∧ introIndex p j .ok = some d) ∨
      ∃ j m k, recoveryParent p n key q.op = some (j,m,k) ∧ certifiedPath p d fuel j m k) := by
  simp only [certifiedPath,plan] at path
  cases h : q.ty.fields.find? (·.name == n) <;> rw [h] at path <;> try contradiction
  rename_i f
  simp only [Bool.and_eq_true] at path
  obtain ⟨⟨⟨⟨_,sub⟩,_⟩,someOrigin⟩,tail⟩ := path
  refine ⟨intact_key sub,⟨f,rfl,fun empty => by simp [empty] at someOrigin⟩,?_⟩
  split at tail
  · rename_i j eq
    exact .inl ⟨j,eq,beq_iff_eq.mp (Bool.and_eq_true_iff.mp tail).1⟩
  · split at tail <;> try contradiction
    exact .inr ⟨_,_,_,by assumption,tail⟩

end DanaCore

namespace DanaCore

def preservesAnchor (op : Op) :=
  ∀ p i ctx t inputs bags perms macs ys prior d fuel n key j m k,
    lineageParents p i bags prior → typedBag t ys →
    inferRaw p i op ctx = .ok t →
    evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys →
    n ∈ t.names → key ⊆ t.names →
    recoveryParent p n key op = some (j,m,k) → certifiedPath p d fuel j m k →
    Anchored ⟨t,ys,planDeps p i op perms prior⟩ d n key

theorem parent_anchor {p i bags prior j t d fuel m k}
    (parents : lineageParents p i bags prior) (h : priorTy p i j = .ok t)
    (path : certifiedPath p d fuel j m k) :
    (prior j).ty = t ∧ bags[j]? = some (prior j).rows ∧ typedBag (prior j).ty (prior j).rows ∧
      k ⊆ (prior j).ty.names ∧
      (∃ f, (prior j).ty.fields.find? (·.name == m) = some f ∧ f.grain.origins ≠ []) ∧
      Anchored (prior j) d m k := by
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  refine ⟨ty,lookup,valid.keys.1,?_,?_,valid.recover _ _ _ _ path⟩
  all_goals cases fuel <;> try contradiction
  all_goals rw [ty]
  · exact (path_info plan path).1
  · exact (path_info plan path).2.1

theorem read_anchor (t rows d n key) :
    Anchored ⟨t,rows,fun _ => baseOccurrence d⟩ d n key := by
  constructor
  · simp [baseOccurrence]
  · intro x _ u
    simp [baseOccurrence,List.count_cons]
    split <;> decide
  · intro x hx y hy u hu hv
    simp [baseOccurrence] at hu hv
    have eq : x.2 = y.2 := congrArg Occurrence.index (hu.symm.trans hv)
    have a := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hx).2
    have b := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hy).2
    rw [eq,b] at a
    intro m _
    rw [Option.some.inj a]

theorem selection_anchor (op j) (simple : simpleSelection op = some j)
    (edge : ∀ p n key, recoveryParent p n key op = some (j,n,key))
    (deps : ∀ p i perms prior, planDeps p i op perms prior =
      through (selectedIndices i op (prior j).ty (prior j).rows perms) (prior j).deps)
    (names : ∀ p i t ctx, inferRaw p i op ctx = .ok t →
      ∃ a, priorTy p i j = .ok a ∧ t.names = a.names) : preservesAnchor op := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j' m k parents _ check run _ _ next path
  rw [edge] at next
  cases next
  obtain ⟨_,h,same⟩ := names _ _ _ _ check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  obtain ⟨sub,eq⟩ := exact_selection simple plan lookup run
  rw [← ty] at sub eq same
  exact unchanged_anchor (valid.recover _ _ _ _ path) eq sub same (by simp [deps,through])

theorem where_anchor (j e) : preservesAnchor (.where j e) := by
  apply selection_anchor _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  exact ⟨_,prior,rfl⟩

theorem limit_anchor (j n) : preservesAnchor (.limit j n) := by
  apply selection_anchor _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h
  cases h
  exact ⟨_,prior,rfl⟩

theorem sort_anchor (j os) : preservesAnchor (.sort j os) := by
  apply selection_anchor _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h
  repeat obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  exact ⟨_,prior,rfl⟩

theorem dedupe_anchor (j ns) : preservesAnchor (.dedupe j ns) := by
  apply selection_anchor _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h
  repeat obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  refine ⟨_,prior,?_⟩
  rw [TableTy.names,List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

theorem distinct_anchor (j) : preservesAnchor (.distinct j) := by
  apply selection_anchor _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h
  repeat obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  refine ⟨_,prior,?_⟩
  rw [TableTy.names,List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

theorem shuffle_anchor (j) : preservesAnchor (.shuffle j) := by
  apply selection_anchor _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx check
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  exact ⟨_,(prior_found h).1,rfl⟩

theorem declassify_anchor (j n reason) : preservesAnchor (.declassify j n reason) := by
  apply selection_anchor _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx check
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  refine ⟨_,(prior_found h).1,?_⟩
  rw [TableTy.names,List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

end DanaCore
