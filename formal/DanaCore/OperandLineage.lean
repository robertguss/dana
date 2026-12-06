import DanaCore.Recovery

namespace DanaCore

theorem current_worst {a b} (h : worst a b = .current) : a = .current ∧ b = .current := by
  cases a <;> cases b <;> simp_all [worst]

def hasDomain (e : Expr) (d : Nat) := ∃ o ∈ e.grain.origins, o.plan = d

theorem current_operands {es} (ok : operandRisk es = .current) :
    (∀ e ∈ es, e.grain.risk = .current) ∧
    es.Pairwise (fun a b => ∀ d, hasDomain a d → ¬hasDomain b d) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [operandRisk] at ok
    split at ok <;> try contradiction
    rename_i disjoint
    obtain ⟨head,tail⟩ := current_worst ok
    obtain ⟨valid,pairs⟩ := ih tail
    refine ⟨by simpa [head] using valid,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
    rintro x hx d ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact disjoint (List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr
      ⟨x,hx,List.any_eq_true.mpr ⟨b,hb,beq_iff_eq.mpr eq⟩⟩⟩)

def supported (e : Expr) (xs : Lineage) := ∀ u ∈ xs, hasDomain e u.domain

theorem operand_mass {es} (ok : operandRisk es = .current)
    (lineage : Expr → Lineage)
    (domains : ∀ e ∈ es, supported e (lineage e))
    (current : ∀ e ∈ es, e.grain.risk = .current → ∀ u, (lineage e).count u ≤ 1)
    (u : Occurrence) : (es.flatMap lineage).count u ≤ 1 := by
  obtain ⟨valid,pairs⟩ := current_operands ok
  clear ok
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨separate,rest⟩ := List.pairwise_cons.mp pairs
    rw [List.flatMap_cons,List.count_append]
    by_cases h : u ∈ lineage e
    · have absent : u ∉ es.flatMap lineage := by
        intro mem
        obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp mem
        exact separate x hx u.domain (domains e List.mem_cons_self u h)
          (domains x (List.mem_cons_of_mem _ hx) u hu)
      rw [List.count_eq_zero_of_not_mem absent,Nat.add_zero]
      exact current e List.mem_cons_self (valid e List.mem_cons_self) u
    rw [List.count_eq_zero_of_not_mem h,Nat.zero_add]
    exact ih (fun x hx => domains x (List.mem_cons_of_mem _ hx))
      (fun x hx => current x (List.mem_cons_of_mem _ hx))
      (fun x hx => valid x (List.mem_cons_of_mem _ hx)) rest

end DanaCore

namespace DanaCore

abbrev Dependencies := String → IndexedRow → Lineage

def carries (g : ColGrain) (rows : List α) (lineage : α → Lineage) :=
  (∀ x ∈ rows, ∀ u ∈ lineage x, ∃ o ∈ g.origins, o.plan = u.domain) ∧
  ∀ u, multiplicity u lineage rows ≤ 1

def currentFields (fs : List Field) (rows : Rows) (deps : Dependencies) :=
  ∀ n f, fs.find? (·.name == n) = some f → f.grain.risk = .current →
    carries f.grain rows.zipIdx (deps n)

def operands : Term → List Expr
  | .lit _ | .field _ => []
  | .if c a b => [c,a,b]
  | .un _ x | .bucket x _ | .round x _ => [x]
  | .bin _ x y => [x,y]
  | .interpolate _ parts => parts.map Prod.fst

theorem smaller_operand {ty l f g term x} (h : x ∈ operands term) :
    sizeOf x < sizeOf (Expr.e ty l f g term) := by
  cases term <;> simp [operands] at h ⊢
  all_goals try grind
  obtain ⟨s,mem⟩ := h
  have bound := List.sizeOf_lt_of_mem mem
  simp at bound
  omega

def fieldRef : Term → Option String
  | .field n => some n
  | _ => none

def expressionLineage (deps : Dependencies) (r : IndexedRow) (e : Expr) : Lineage :=
  match e with
  | .e _ _ _ _ term =>
    match fieldRef term with
    | some n => deps n r
    | _ => (operands term).attach.flatMap fun x => expressionLineage deps r x.val
termination_by sizeOf e
decreasing_by exact smaller_operand x.property

theorem child_checks {fs ty l f g term} (ok : validExpr fs (.e ty l f g term)) :
    annotations fs ty term (operands term) = (l,f,g) ∧
      ∀ x ∈ operands term, validExpr fs x := by
  rw [validExpr.eq_def] at ok
  cases term <;> simp [operands] at ok ⊢ <;> grind

theorem combined_annotation {fs ty l f g term}
    (ann : annotations fs ty term (operands term) = (l,f,g))
    (ordinary : ∀ n, term ≠ .field n) (active : g.risk = .current) :
    operandRisk (operands term) = .current ∧
    ∀ x ∈ operands term, ∀ o ∈ x.grain.origins, o ∈ g.origins := by
  suffices operandRisk (operands term) = .current ∧
      g.origins = orderedOrigins ((operands term).flatMap (·.grain.origins)) by
    refine ⟨this.1,?_⟩
    intro x hx o ho
    rw [this.2]
    exact List.mem_mergeSort.mpr (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨x,hx,ho⟩))
  cases term <;> try solve | exact False.elim (ordinary _ rfl)
  all_goals
    simp only [annotations,Id.run,Pure.pure,orderedOrigins] at ann ⊢
    repeat split at ann
    all_goals cases ann <;> simp_all
    all_goals split at active <;> simp_all
    all_goals split <;> rfl

end DanaCore

namespace DanaCore

theorem combined_mass (rows : List α) (es : List Expr) (lineage : Expr → α → Lineage)
    (active : operandRisk es = .current)
    (sound : ∀ e ∈ es, carries e.grain rows (lineage e)) (u : Occurrence) :
    multiplicity u (fun r => es.flatMap (fun e => lineage e r)) rows ≤ 1 := by
  have bound := operand_mass active (fun e => rows.flatMap (lineage e)) (by
    intro e he v hv
    obtain ⟨r,hr,hv⟩ := List.mem_flatMap.mp hv
    exact (sound e he).1 r hr v hv) (by
    intro e he _ v
    rw [← multiplicity_flatten]
    exact (sound e he).2 v) u
  simp only [multiplicity,List.count_flatMap,Function.comp_def] at bound ⊢
  rw [sum_swap]
  exact bound

theorem expression_current {fs rows deps} (fields : currentFields fs rows deps)
    (e : Expr) (valid : validExpr fs e) (active : e.grain.risk = .current) :
    carries e.grain rows.zipIdx (fun r => expressionLineage deps r e) := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) with
  | h e ih =>
    obtain ⟨ty,l,f,g,t⟩ := e
    obtain ⟨ann,children⟩ := child_checks valid
    by_cases field : ∃ n, t = .field n
    · obtain ⟨n,rfl⟩ := field
      cases found : fs.find? (·.name == n) with
      | none => rw [validExpr.eq_def] at valid; simp [termType,found] at valid
      | some col =>
        simp [annotations,found] at ann
        obtain ⟨_,_,rfl⟩ := ann
        simpa only [expressionLineage,fieldRef,Expr.grain] using fields n col found active
    have ordinary : ∀ n, t ≠ .field n := fun n h => field ⟨n,h⟩
    have empty : fieldRef t = none := by cases t <;> simp_all [fieldRef]
    obtain ⟨ok,origins⟩ := combined_annotation ann ordinary active
    have sound : ∀ x ∈ operands t, carries x.grain rows.zipIdx (fun r => expressionLineage deps r x) := by
      intro x hx
      exact ih x (smaller_operand hx) (children x hx) ((current_operands ok).1 x hx)
    have expand (r) : expressionLineage deps r (.e ty l f g t) =
        (operands t).flatMap (fun x => expressionLineage deps r x) := by
      rw [expressionLineage]
      simp [empty]
    simp only [expand,Expr.grain]
    refine ⟨?_,combined_mass _ _ (fun x r => expressionLineage deps r x) ok sound⟩
    intro r hr u hu
    obtain ⟨x,hx,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨o,ho,eq⟩ := (sound x hx).1 r hr u hu
    exact ⟨o,origins x hx o ho,eq⟩

end DanaCore
