import DanaCore.MatchedLineage

namespace DanaCore

def recoverySound (p : Program) (i : Nat) (b : AnnotatedBag) :=
  ∀ fuel n key f, b.ty.fields.find? (·.name == n) = some f → recoverable p fuel i n key →
    (∀ r ∈ b.rows.zipIdx, ∀ u ∈ b.deps n r, ∃ o ∈ f.grain.origins, o.plan = u.domain) ∧
    ∀ u, determined u (b.deps n) (project b.ty.names key ∘ Prod.fst) b.rows.zipIdx

structure ValidBag (p : Program) (i : Nat) (b : AnnotatedBag) : Prop where
  keys : keyBag b.ty b.rows
  good : b.good
  recover : recoverySound p i b

theorem found_field {t : TableTy} (unique : t.names.Nodup) {f} (mem : f ∈ t.fields) :
    t.fields.find? (·.name == f.name) = some f := by
  have lookup := unique_lookup t unique f mem
  unfold TableTy.lookup at lookup
  split at lookup <;> try contradiction
  cases lookup
  assumption

theorem recovered_carries {p i b} (valid : ValidBag p i b) {f key}
    (mem : f ∈ b.ty.fields) (cert : recoverable p p.plans.length i f.name key) :
    carries f.grain (retainedIndices (project b.ty.names key) b.rows) (b.deps f.name) := by
  obtain ⟨support,det⟩ := valid.recover _ _ _ _ (found_field valid.keys.1.1 mem) cert
  exact ⟨fun x h => support x (firstPer_subset _ _ _ h),fun u => recovered_mass _ _ _ _ (det u)⟩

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
      | cons k ks => exact ⟨⟨d,k⟩,by simp [h],rfl⟩
    · obtain ⟨q,hq,rfl⟩ := ty
      rw [bad] at hq
      unfold declaredQuarantine at hq
      split at hq <;> try contradiction
      cases hq
      rename_i _ _
      cases arm <;> simp_all <;> rcases hf with rfl|rfl|rfl <;> simp

theorem derive_lineage (b : AnnotatedBag) (i xs t ys) (good : b.good)
    (size : ys.length = b.rows.length) (check : deriveType b.ty i xs = .ok t) :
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
    exact good _ _ (by assumption) active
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
    have prior := good _ _ hit
    exact prior active
  · rename_i changed
    rw [ite_eq_right changed]
    obtain ⟨ty,l,f,g,term⟩ := e
    cases found
    simp only at active ⊢
    split at active <;> rename_i h <;> simp [h] at active ⊢
    all_goals
      have proof := materialized_current (t := b.ty) good i (some (.e ty l f g term))
        (by intro x eq; cases eq; exact ⟨ok,active⟩)
      simpa [carries,measureOrigins,h] using proof

end DanaCore
