import DanaCore.RemainingPlans

namespace DanaCore

theorem project_payloads_congr {ns1 ns2 key : List String} {r1 r2 : List Value}
    (h : ∀ m ∈ key, ((ns1.zip r1).lookup m).map Value.payload = ((ns2.zip r2).lookup m).map Value.payload) :
    (project ns1 key r1).map Value.payload = (project ns2 key r2).map Value.payload := by
  induction key with
  | nil => rfl
  | cons k ks ih =>
    have hk := h k List.mem_cons_self
    have hks := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    simp only [project,List.filterMap_cons]
    cases h1 : (ns1.zip r1).lookup k <;> cases h2 : (ns2.zip r2).lookup k <;> rw [h1,h2] at hk
    · exact hks
    · cases hk
    · cases hk
    · simp only [Option.map_some,Option.some.injEq] at hk
      simpa [project,hk] using hks

theorem project_eq_congr {ns1 ns2 key : List String} {r1 r2 : List Value}
    (h : ∀ m ∈ key, (ns1.zip r1).lookup m = (ns2.zip r2).lookup m) :
    (project ns1 key r1).map Value.payload = (project ns2 key r2).map Value.payload :=
  project_payloads_congr (fun m hm => congrArg (Option.map Value.payload) (h m hm))

theorem inherited_anchor {p inputs a b d old key origKey n out}
    (h : Anchored p inputs a d old key origKey)
    (copy : ∀ y ∈ b.rows.zipIdx, b.deps n y = [] ∨
      ∃ x ∈ a.rows.zipIdx,
        (project b.ty.names out y.1).map Value.payload =
          (project a.ty.names key x.1).map Value.payload ∧
        b.deps n y = a.deps old x) :
    Anchored p inputs b d n out origKey := by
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
  · intro y hy u hu
    rcases copy y hy with empty|⟨x,hx,same,eq⟩
    · simp [empty] at hu
    obtain ⟨t,rows,srcRow,hread,hsrc,hp⟩ := h.bound x hx u (eq ▸ hu)
    exact ⟨t,rows,srcRow,hread,hsrc,same.trans hp⟩

theorem indexed_origin {xs : List α} {rows : Rows} (size : rows.length = xs.length)
    {y} (mem : y ∈ rows.zipIdx) :
    ∃ x ∈ xs, xs[y.2]? = some x ∧ rows[y.2]? = some y.1 := by
  obtain ⟨r,i⟩ := y
  have found : rows[i]? = some r := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp mem).2
  have lt : i < xs.length := size ▸ (List.getElem?_eq_some_iff.mp found).choose
  exact ⟨xs[i],List.getElem_mem lt,List.getElem?_eq_getElem lt,found⟩

theorem mapped_anchor {α : Type} {p inputs a b d old key origKey n out}
    (h : Anchored p inputs a d old key origKey)
    {xs : List α} {compute : α → Except Code (List Value)}
    (run : xs.mapM compute = .ok b.rows) (parent : α → Option IndexedRow)
    (deps : b.deps n = atRow xs (fun t => ((parent t).map (a.deps old)).getD []))
    (source : ∀ t ∈ xs, ∀ x, parent t = some x → x ∈ a.rows.zipIdx)
    (intact : ∀ t ∈ xs, ∀ x, parent t = some x → ∀ y, compute t = .ok y →
      (project b.ty.names out y).map Value.payload =
        (project a.ty.names key x.1).map Value.payload) :
    Anchored p inputs b d n out origKey := by
  apply inherited_anchor h
  intro y hy
  obtain ⟨t,ht,hx,found⟩ := indexed_origin (mapped_size run) hy
  rw [deps,atRow,hx]
  cases hp : parent t with
  | none => simp [hp]
  | some x =>
    exact .inr ⟨x,source t ht x hp,intact t ht x hp y.1 (mapped_index run _ _ _ hx found),by simp [hp]⟩

theorem projected_anchor {α : Type} {p inputs a b d old key origKey n out}
    (h : Anchored p inputs a d old key origKey)
    {xs : List α} (render : α → List Value) (eq : xs.map render = b.rows)
    (parent : α → Option IndexedRow)
    (deps : b.deps n = atRow xs (fun t => ((parent t).map (a.deps old)).getD []))
    (source : ∀ t ∈ xs, ∀ x, parent t = some x → x ∈ a.rows.zipIdx)
    (intact : ∀ t ∈ xs, ∀ x, parent t = some x →
      (project b.ty.names out (render t)).map Value.payload =
        (project a.ty.names key x.1).map Value.payload) :
    Anchored p inputs b d n out origKey := by
  apply mapped_anchor h ((pure_map xs render).trans (congrArg Except.ok eq)) parent deps source
  intro t ht x hx y hy
  cases hy
  exact intact t ht x hx

theorem unchanged_anchor {p inputs a b d n key origKey}
    (h : Anchored p inputs a d n key origKey)
    {xs : List IndexedRow} (eq : xs.map Prod.fst = b.rows) (sub : selected a.rows.zipIdx xs)
    (names : b.ty.names = a.ty.names) (deps : b.deps n = atRow xs (a.deps n)) :
    Anchored p inputs b d n key origKey := by
  apply projected_anchor h _ eq some deps
  · rintro x hx _ eq; cases eq
    obtain ⟨_,keep,perm⟩ := sub
    exact keep.subset (perm.mem_iff.mpr hx)
  · rintro x _ _ e; cases e
    rw [names]

theorem path_info {p d fuel i n key origKey q} (plan : p.plans[i]? = some q)
    (path : certifiedPath p d (fuel+1) i n key = some (d, origKey)) :
    key ⊆ q.ty.names ∧ (∃ f, q.ty.fields.find? (·.name == n) = some f ∧ f.grain.origins ≠ []) ∧
    ((∃ j, q.op = .read j .ok ∧ introIndex p j .ok = some d ∧ origKey = key) ∨
     (∃ a b, q.op = .union a b ∧ a < i ∧ b < i ∧
       certifiedPath p d fuel a n key = some (d, origKey) ∧
       certifiedPath p d fuel b n key = some (d, origKey)) ∨
      ∃ j m k, recoveryParent p n key q.op = some (j,m,k) ∧ j < i ∧
        certifiedPath p d fuel j m k = some (d, origKey)) := by
  unfold certifiedPath at path
  rw [plan] at path
  dsimp only at path
  cases h : q.ty.fields.find? (·.name == n) <;> rw [h] at path <;> try contradiction
  rename_i f
  dsimp only at path
  split at path <;> try contradiction
  rename_i cond
  simp only [Bool.and_eq_true] at cond
  obtain ⟨⟨⟨_,sub⟩,_⟩,someOrigin⟩ := cond
  refine ⟨intact_key sub,⟨f,rfl,fun empty => by simp [empty] at someOrigin⟩,?_⟩
  split at path
  · rename_i j eq
    split at path <;> try contradiction
    rename_i rcond
    cases path
    exact .inl ⟨j,eq,beq_iff_eq.mp (Bool.and_eq_true_iff.mp rcond).1,rfl⟩
  · rename_i a b eq
    split at path <;> try contradiction
    rename_i bounds
    simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
    split at path <;> try contradiction
    rename_i left right hl hr
    split at path <;> try contradiction
    rename_i eqpair
    cases path
    have eqr : (d,origKey) = right := beq_iff_eq.mp eqpair
    subst eqr
    exact .inr (.inl ⟨a,b,eq,bounds.1,bounds.2,hl,hr⟩)
  · split at path <;> try contradiction
    rename_i j m k hrec
    split at path <;> try contradiction
    rename_i hlt
    exact .inr (.inr ⟨j,m,k,hrec,by simpa using hlt,path⟩)

end DanaCore

namespace DanaCore

def preservesAnchor (op : Op) :=
  ∀ p i ctx t inputs bags perms macs ys prior d fuel n key origKey j m k,
    lineageParents p inputs i bags prior → typedBag t ys →
    inferRaw p i op ctx = .ok t →
    evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys →
    n ∈ t.names → key ⊆ t.names →
    recoveryParent p n key op = some (j,m,k) → certifiedPath p d fuel j m k = some (d, origKey) →
    Anchored p inputs ⟨t,ys,planDeps p i op perms prior⟩ d n key origKey

theorem parent_anchor {p inputs i bags prior j t d fuel m k origKey}
    (parents : lineageParents p inputs i bags prior) (h : priorTy p i j = .ok t)
    (path : certifiedPath p d fuel j m k = some (d, origKey)) :
    (prior j).ty = t ∧ bags[j]? = some (prior j).rows ∧ typedBag (prior j).ty (prior j).rows ∧
      k ⊆ (prior j).ty.names ∧
      (∃ f, (prior j).ty.fields.find? (·.name == m) = some f ∧ f.grain.origins ≠ []) ∧
      Anchored p inputs (prior j) d m k origKey := by
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  refine ⟨ty,lookup,valid.keys.1,?_,?_,valid.recover _ _ _ _ _ path⟩
  all_goals cases fuel <;> try contradiction
  all_goals rw [ty]
  · exact (path_info plan path).1
  · exact (path_info plan path).2.1

theorem read_anchor {p inputs t rows d n key}
    (hread : readSourceRows p inputs d = some (t, rows)) :
    Anchored p inputs ⟨t,rows,fun _ => baseOccurrence d⟩ d n key key := by
  constructor
  · simp [baseOccurrence]
  · intro x _ u
    simp [baseOccurrence,List.count_cons]
    split <;> decide
  · intro x hx u hu
    simp [baseOccurrence] at hu
    subst hu
    have found : rows[x.2]? = some x.1 := by
      simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hx).2
    exact ⟨t,rows,x.1,hread,found,rfl⟩

theorem selection_anchor (op j) (simple : simpleSelection op = some j)
    (edge : ∀ p n key, recoveryParent p n key op = some (j,n,key))
    (deps : ∀ p i perms prior, planDeps p i op perms prior =
      through (selectedIndices i op (prior j).ty (prior j).rows perms) (prior j).deps)
    (names : ∀ p i t ctx, inferRaw p i op ctx = .ok t →
      ∃ a, priorTy p i j = .ok a ∧ t.names = a.names) : preservesAnchor op := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key origKey j' m k parents _ check run _ _ next path
  rw [edge] at next
  cases next
  obtain ⟨_,h,same⟩ := names _ _ _ _ check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  obtain ⟨sub,eq⟩ := exact_selection simple plan lookup run
  rw [← ty] at sub eq same
  exact unchanged_anchor (valid.recover _ _ _ _ _ path) eq sub same (by simp [deps,through])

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
