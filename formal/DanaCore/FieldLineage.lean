import DanaCore.MatchedLineage

namespace DanaCore

structure Anchored (p : Program) (inputs : Array (Rows × Rows)) (b : AnnotatedBag)
    (domain : Nat) (n : String) (key origKey : List String) : Prop where
  source : ∀ x ∈ b.rows.zipIdx, ∀ u ∈ b.deps n x, u.domain = domain
  single : ∀ x ∈ b.rows.zipIdx, ∀ u, (b.deps n x).count u ≤ 1
  bound : ∀ x ∈ b.rows.zipIdx, ∀ u ∈ b.deps n x,
    ∃ t rows srcRow, readSourceRows p inputs domain = some (t, rows) ∧
      rows[u.index]? = some srcRow ∧
      (project b.ty.names key x.1).map Value.payload =
        (project t.names origKey srcRow).map Value.payload

def recoverySound (p : Program) (inputs : Array (Rows × Rows)) (i : Nat) (b : AnnotatedBag) :=
  ∀ d fuel n key origKey, certifiedPath p d fuel i n key = some (d, origKey) →
    Anchored p inputs b d n key origKey

theorem certifiedPath_domain {p d fuel i n key d' origKey}
    (h : certifiedPath p d fuel i n key = some (d', origKey)) : d' = d := by
  induction fuel generalizing i n key with
  | zero => simp [certifiedPath] at h
  | succ fuel ih =>
    unfold certifiedPath at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h
    · split at h <;> try contradiction
      cases h; rfl
    · split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i left right hl _
      split at h <;> try contradiction
      cases h
      exact ih hl
    · split at h <;> try contradiction
      split at h <;> try contradiction
      exact ih h

theorem project_eq_of_payloads {t : TableTy} {key : List String} {x y : List Value}
    (unique : t.names.Nodup) (hx : rowConforms t x) (hy : rowConforms t y)
    (eq : (project t.names key x).map Value.payload = (project t.names key y).map Value.payload) :
    project t.names key x = project t.names key y := by
  induction key with
  | nil => simp [project]
  | cons k ks ih =>
    simp only [project,List.filterMap_cons] at eq ⊢
    by_cases mem : k ∈ t.names
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
      obtain ⟨vx,hvx,tx,_⟩ := lookup_value hx (unique_lookup t unique f hf)
      obtain ⟨vy,hvy,ty,_⟩ := lookup_value hy (unique_lookup t unique f hf)
      rw [hvx,hvy] at eq ⊢
      simp only [List.map_cons,List.cons.injEq] at eq ⊢
      have veq : vx = vy := by
        cases vx; cases vy
        simp only [Value.mk.injEq]
        exact ⟨tx.trans ty.symm,eq.1⟩
      exact ⟨veq,ih eq.2⟩
    · rw [lookup_missing mem,lookup_missing mem] at eq ⊢
      exact ih eq

theorem Anchored.determinant {p inputs b d n key origKey}
    (typed : typedBag b.ty b.rows) (h : Anchored p inputs b d n key origKey) (u) :
    determined u (b.deps n) (project b.ty.names key ∘ Prod.fst) b.rows.zipIdx := by
  by_cases present : ∃ x ∈ b.rows.zipIdx, u ∈ b.deps n x
  · obtain ⟨x,hx,hu⟩ := present
    obtain ⟨t,rows,srcRow,hread,hsrc,hpx⟩ := h.bound x hx u hu
    refine ⟨project b.ty.names key x.1,?_⟩
    intro y hy
    by_cases mem : u ∈ b.deps n y
    · have pos := List.count_pos_iff.mpr mem
      have bound := h.single y hy u
      obtain ⟨t',rows',srcRow',hread',hsrc',hpy⟩ := h.bound y hy u mem
      rw [hread] at hread'; cases hread'
      rw [hsrc] at hsrc'; cases hsrc'
      have hx' : x.1 ∈ b.rows := by simpa using List.mem_map_of_mem (f := Prod.fst) hx
      have hy' : y.1 ∈ b.rows := by simpa using List.mem_map_of_mem (f := Prod.fst) hy
      exact .inr ⟨by omega,project_eq_of_payloads typed.1 (typed.2 y.1 hy') (typed.2 x.1 hx') (hpy.trans hpx.symm)⟩
    exact .inl (List.count_eq_zero_of_not_mem mem)
  exact ⟨[],fun x hx => .inl (List.count_eq_zero_of_not_mem (fun hu => present ⟨x,hx,hu⟩))⟩

structure ValidBag (p : Program) (inputs : Array (Rows × Rows)) (i : Nat) (b : AnnotatedBag) : Prop where
  plan : ∃ q, p.plans[i]? = some q ∧ q.ty = b.ty
  keys : keyBag b.ty b.rows
  good : b.good
  stream : ∃ S, streamSpec p inputs i b S
  recover : recoverySound p inputs i b

theorem found_field {t : TableTy} (unique : t.names.Nodup) {f} (mem : f ∈ t.fields) :
    t.fields.find? (·.name == f.name) = some f := by
  have lookup := unique_lookup t unique f mem
  unfold TableTy.lookup at lookup
  split at lookup <;> try contradiction
  cases lookup
  assumption

theorem recovered_carries {p inputs i b} (valid : ValidBag p inputs i b) {f key}
    (mem : f ∈ b.ty.fields) (cert : recoverable p p.plans.length i f.name key) :
    carries f.grain (retainedIndices (project b.ty.names key) b.rows) (b.deps f.name) := by
  obtain ⟨q,plan,ty⟩ := valid.plan
  unfold recoverable at cert
  simp only [plan,Option.bind_some,ty,found_field valid.keys.1.1 mem] at cert
  cases h : f.grain.origins.head? with
  | none => rw [h] at cert; contradiction
  | some o =>
    rw [h] at cert
    dsimp only at cert
    cases hp : certifiedPath p o.plan p.plans.length i f.name key with
    | none => rw [hp] at cert; contradiction
    | some pair =>
      obtain ⟨d',origKey⟩ := pair
      have eqd := certifiedPath_domain hp
      subst eqd
      have anchor := valid.recover o.plan _ _ _ origKey hp
      refine ⟨?_,fun u => recovered_mass _ _ _ _ (anchor.determinant valid.keys.1 u)⟩
      intro x hx u hu
      exact ⟨o,List.mem_of_mem_head? h,(anchor.source x (firstPer_subset _ _ _ hx) u hu).symm⟩

theorem read_lineage {p ctx i t j arm s} (checked : check p ctx = .ok ())
    (plan : p.plans[i]? = some ⟨t,.read j arm⟩) (src : p.sources[j]? = some s)
    (inferred : inferPlan p i (.read j arm) ctx = .ok t) (rows : Rows) :
    ∀ f ∈ t.fields, carries f.grain rows.zipIdx (baseOccurrence ((introIndex p j arm).getD i)) := by
  obtain ⟨fields,bad,_⟩ := source_schema ((graph_checked checked).1 (s,j)
    (by simp [List.mem_zipIdx_iff_le_and_getElem?_sub,src]))
  have ty := read_type p i ctx j arm t s src inferred
  cases h : introIndex p j arm with
  | none =>
    have no := List.findIdx?_eq_none_iff.mp h _ (List.mem_of_getElem? plan)
    change (Op.read j arm == Op.read j arm) = false at no
    simp [BEq.beq,instBEqOp.beq] at no
    split at no <;> contradiction
  | some d =>
    intro f hf
    apply carries_origins (fresh_carries d rows)
    intro o ho
    simp at ho
    subst o
    split at ty
    · subst t
      change f ∈ s.ty.accepted.fields at hf
      rw [fields] at hf
      rename_i ok
      have eq : arm = .ok := by simpa using ok
      subst arm
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
      cases s.ty.accepted.grain.keys with
      | nil => simp [h]
      | cons k ks => exact ⟨⟨d,0,k⟩,by simp [h],rfl⟩
    · obtain ⟨q,hq,rfl⟩ := ty
      rw [bad] at hq
      unfold declaredQuarantine at hq
      split at hq <;> try contradiction
      cases hq
      rename_i _ _
      cases arm <;> simp_all <;> rcases hf with rfl|rfl|rfl <;> simp

theorem derive_lineage (b : AnnotatedBag) (reads i xs t ys) (good : b.good)
    (size : ys.length = b.rows.length) (check : deriveType b.ty reads i xs = .ok t) :
    currentFields t.fields ys (assignedDeps b i xs) := by
  unfold deriveType at check
  obtain ⟨_,valid,check⟩ := ok_bind check
  obtain ⟨_,fields,check⟩ := ok_bind check
  cases check
  simp [require] at valid
  apply retained_current
  intro f hf active
  obtain ⟨n,_,found⟩ := mapped_ok fields f hf
  have name := assigned_name found
  rw [assignedDeps,name]
  apply reindex_carries (by simpa using size)
  unfold assignedField at found
  cases h : xs.lookup n <;> rw [h] at found
  · dsimp only at found
    unfold TableTy.lookup at found
    split at found <;> try contradiction
    cases found
    exact good.1 _ _ (by assumption) active
  rename_i e
  have mem : (n,e) ∈ xs := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]
  have ok := valid.2.2 n e mem
  dsimp only at found ⊢
  split at found
  · rename_i identity
    obtain ⟨_,old,found⟩ := ok_bind found
    cases found
    unfold TableTy.lookup at old
    split at old <;> try contradiction
    rename_i hit
    cases old
    rw [ite_eq_left identity]
    have prior := good.1 _ _ hit
    exact prior active
  · rename_i changed
    rw [ite_eq_right changed]
    obtain ⟨ty,l,f,g,term⟩ := e
    cases found
    simp only at active ⊢
    split at active <;> rename_i h <;> simp [h] at active ⊢
    all_goals
      have proof := materialized_current (t := b.ty) good.1 good.2 reads i (some (.e ty l f g term))
        (by intro x eq; cases eq; exact ⟨ok,active⟩)
      simpa [carries,measureOrigins,h] using proof

end DanaCore
