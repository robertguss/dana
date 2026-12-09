import DanaCore.Recovery

namespace DanaCore

theorem current_worst {a b} (h : worst a b = .current) : a = .current ∧ b = .current := by
  cases a <;> cases b <;> simp_all [worst]

theorem nonadd_worst {a b} (h : worst a b ≠ .nonAdditive) : a ≠ .nonAdditive ∧ b ≠ .nonAdditive := by
  cases a <;> cases b <;> simp_all [worst]

def hasDomain (e : Expr) (d : Nat) := ∃ o ∈ e.grain.origins, o.plan = d

theorem coherentOrigins_iff {os : List Origin} :
    coherentOrigins os = true ↔ ∀ o1 ∈ os, ∀ o2 ∈ os, o1.plan = o2.plan → o1.stream = o2.stream := by
  unfold coherentOrigins
  simp only [Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro h o1 h1 o2 h2 eq
    have h1' := h o1 h1
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h1'
    apply Classical.byContradiction
    intro ne
    exact h1' ⟨o2,h2,eq,ne⟩
  · intro h o1 h1
    simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    rintro ⟨o2,h2,eq,ne⟩
    exact ne (h o1 h1 o2 h2 eq)

theorem coherentOrigins_subset {a b : List Origin} (sub : ∀ o ∈ a, o ∈ b)
    (h : coherentOrigins b = true) : coherentOrigins a = true := by
  rw [coherentOrigins_iff] at h ⊢
  intro o1 h1 o2 h2 eq
  exact h o1 (sub o1 h1) o2 (sub o2 h2) eq

theorem mem_orderedOrigins {o : Origin} {os : List Origin} :
    o ∈ orderedOrigins os ↔ o ∈ os := by
  unfold orderedOrigins
  rw [List.mem_mergeSort,List.mem_eraseDups]

theorem coherentOrigins_ordered {os : List Origin} :
    coherentOrigins (orderedOrigins os) = coherentOrigins os := by
  apply Bool.eq_iff_iff.mpr
  simp only [coherentOrigins_iff,mem_orderedOrigins]

theorem foldl_worst_current {es : List Expr} {r : Risk}
    (h : es.foldl (fun acc e => worst acc e.grain.risk) r = .current) :
    r = .current ∧ ∀ e ∈ es, e.grain.risk = .current := by
  induction es generalizing r with
  | nil => simpa using h
  | cons e es ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨w,rest⟩ := ih h
    obtain ⟨hr,he⟩ := current_worst w
    exact ⟨hr,by intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact he; exact rest x hx⟩

theorem foldl_worst_nonadd {es : List Expr} {r : Risk}
    (h : es.foldl (fun acc e => worst acc e.grain.risk) r ≠ .nonAdditive) :
    r ≠ .nonAdditive ∧ ∀ e ∈ es, e.grain.risk ≠ .nonAdditive := by
  induction es generalizing r with
  | nil => simpa using h
  | cons e es ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨w,rest⟩ := ih h
    obtain ⟨hr,he⟩ := nonadd_worst w
    exact ⟨hr,by intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact he; exact rest x hx⟩

theorem current_operands {es} (ok : operandRisk es = .current) :
    (∀ e ∈ es, e.grain.risk = .current) ∧
    coherentOrigins (es.flatMap (·.grain.origins)) = true := by
  unfold operandRisk at ok
  dsimp only at ok
  split at ok
  · cases ok
  · rename_i h
    simp only [Bool.not_eq_true'] at h
    exact ⟨(foldl_worst_current ok).2,by simpa using h⟩

theorem nonadd_operands {es} (ok : operandRisk es ≠ .nonAdditive) :
    (∀ e ∈ es, e.grain.risk ≠ .nonAdditive) ∧
    coherentOrigins (es.flatMap (·.grain.origins)) = true := by
  unfold operandRisk at ok
  dsimp only at ok
  split at ok
  · exact False.elim (ok rfl)
  · rename_i h
    simp only [Bool.not_eq_true'] at h
    exact ⟨(foldl_worst_nonadd ok).2,by simpa using h⟩

theorem unique_row_multiplicity {α : Type} [DecidableEq α] {rows : List α} (nodup : rows.Nodup)
    (lineage : α → Lineage) (u : Occurrence)
    (single : ∀ r ∈ rows, (lineage r).count u ≤ 1)
    (unique : ∀ r1 ∈ rows, ∀ r2 ∈ rows, u ∈ lineage r1 → u ∈ lineage r2 → r1 = r2) :
    multiplicity u lineage rows ≤ 1 := by
  induction rows with
  | nil => simp [multiplicity]
  | cons r rs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nodup
    rw [multiplicity,List.map_cons,List.sum_cons]
    by_cases h : u ∈ lineage r
    · have zero : ∀ x ∈ rs, (lineage x).count u = 0 := by
        intro x hx
        apply List.count_eq_zero_of_not_mem
        intro mem
        exact fresh (unique r List.mem_cons_self x (List.mem_cons_of_mem _ hx) h mem ▸ hx)
      have sumz : (rs.map (fun x => (lineage x).count u)).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => 0) zero,sum_const,Nat.mul_zero]
      rw [sumz,Nat.add_zero]
      exact single r List.mem_cons_self
    · rw [List.count_eq_zero_of_not_mem h,Nat.zero_add]
      exact ih tail (fun x hx => single x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => unique x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

theorem nodup_count_le_one {α : Type} [DecidableEq α] {xs : List α} (nd : xs.Nodup) (u : α) :
    xs.count u ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.count_cons]
    by_cases h : x == u
    · have eq : x = u := beq_iff_eq.mp h
      subst eq
      rw [h,List.count_eq_zero_of_not_mem fresh]
      simp
    · simp only [h,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
      exact ih tail

theorem eraseDups_nodup {α : Type} [DecidableEq α] (xs : List α) : xs.eraseDups.Nodup := by
  unfold List.eraseDups
  suffices ∀ (l acc : List α), acc.Nodup → (List.eraseDupsBy.loop (· == ·) l acc).Nodup from
    this xs [] List.nodup_nil
  intro l
  induction l with
  | nil =>
    intro acc h
    simpa [List.eraseDupsBy.loop,List.Nodup,List.pairwise_reverse] using
      h.imp (fun {a b} ne => Ne.symm ne)
  | cons x xs ih =>
    intro acc h
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih acc h
    · rename_i absent
      apply ih (x :: acc)
      apply List.nodup_cons.mpr
      refine ⟨?_,h⟩
      intro mem
      have t : (acc.any fun x2 => x == x2) = true := List.any_eq_true.mpr ⟨x,mem,beq_self_eq_true x⟩
      rw [t] at absent
      cases absent

theorem eraseDups_count_le_one (xs : Lineage) (u : Occurrence) : xs.eraseDups.count u ≤ 1 :=
  nodup_count_le_one (eraseDups_nodup xs) u

theorem operand_mass {es} (ok : operandRisk es = .current)
    {rows : List IndexedRow} (nodup : rows.Nodup)
    (lineage : Expr → IndexedRow → Lineage)
    (domains : ∀ e ∈ es, ∀ r ∈ rows, ∀ u ∈ lineage e r, hasDomain e u.domain)
    (aligned : ∀ e1 ∈ es, ∀ e2 ∈ es, ∀ o1 ∈ e1.grain.origins, ∀ o2 ∈ e2.grain.origins,
      o1.plan = o2.plan → o1.stream = o2.stream →
      ∀ r1 ∈ rows, ∀ r2 ∈ rows, ∀ u, u.domain = o1.plan →
        u ∈ lineage e1 r1 → u ∈ lineage e2 r2 → r1 = r2)
    (u : Occurrence) :
    multiplicity u (fun r => (es.flatMap (fun e => lineage e r)).eraseDups) rows ≤ 1 := by
  obtain ⟨_,coh⟩ := current_operands ok
  apply unique_row_multiplicity nodup _ u (fun _ _ => eraseDups_count_le_one _ _)
  intro r1 h1 r2 h2 hu1 hu2
  obtain ⟨e1,he1,hm1⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hu1)
  obtain ⟨e2,he2,hm2⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hu2)
  obtain ⟨o1,ho1,eq1⟩ := domains e1 he1 r1 h1 u hm1
  obtain ⟨o2,ho2,eq2⟩ := domains e2 he2 r2 h2 u hm2
  have eqs : o1.stream = o2.stream :=
    coherentOrigins_iff.mp coh o1 (List.mem_flatMap.mpr ⟨e1,he1,ho1⟩)
      o2 (List.mem_flatMap.mpr ⟨e2,he2,ho2⟩) (eq1.trans eq2.symm)
  exact aligned e1 he1 e2 he2 o1 ho1 o2 ho2 (eq1.trans eq2.symm) eqs r1 h1 r2 h2 u eq1.symm hm1 hm2

end DanaCore

namespace DanaCore

abbrev Dependencies := String → IndexedRow → Lineage

def carries (g : ColGrain) (rows : List α) (lineage : α → Lineage) :=
  (∀ x ∈ rows, ∀ u ∈ lineage x, ∃ o ∈ g.origins, o.plan = u.domain) ∧
  ∀ u, multiplicity u lineage rows ≤ 1

def currentFields (fs : List Field) (rows : Rows) (deps : Dependencies) :=
  ∀ n f, fs.find? (·.name == n) = some f → f.grain.risk = .current →
    carries f.grain rows.zipIdx (deps n)

def alignedFields (fs : List Field) (rows : Rows) (deps : Dependencies) : Prop :=
  ∀ n1 f1 n2 f2,
    fs.find? (·.name == n1) = some f1 → fs.find? (·.name == n2) = some f2 →
    f1.grain.risk = .current → f2.grain.risk = .current →
    coherentOrigins f1.grain.origins = true → coherentOrigins f2.grain.origins = true →
    ∀ o1 ∈ f1.grain.origins, ∀ o2 ∈ f2.grain.origins,
      o1.plan = o2.plan → o1.stream = o2.stream →
      ∀ r1 ∈ rows.zipIdx, ∀ r2 ∈ rows.zipIdx, ∀ u,
        u.domain = o1.plan → u ∈ deps n1 r1 → u ∈ deps n2 r2 → r1 = r2

def operands : Term → List Expr
  | .lit _ | .field _ => []
  | .if c a b | .ter _ c a b => [c,a,b]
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
    | _ => ((operands term).attach.flatMap fun x => expressionLineage deps r x.val).eraseDups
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
    g.origins = orderedOrigins ((operands term).flatMap (·.grain.origins)) := by
  cases term <;> try solve | exact False.elim (ordinary _ rfl)
  all_goals
    simp only [annotations,Id.run,Pure.pure,orderedOrigins] at ann ⊢
    repeat split at ann
    all_goals cases ann <;> simp_all
    all_goals split at active <;> simp_all
    all_goals split <;> rfl

theorem combined_annotation_nonadd {fs ty l f g term}
    (ann : annotations fs ty term (operands term) = (l,f,g))
    (ordinary : ∀ n, term ≠ .field n) (active : g.risk ≠ .nonAdditive) :
    operandRisk (operands term) ≠ .nonAdditive ∧
    g.origins = orderedOrigins ((operands term).flatMap (·.grain.origins)) := by
  cases term <;> try solve | exact False.elim (ordinary _ rfl)
  all_goals
    simp only [annotations,Id.run,Pure.pure,orderedOrigins] at ann ⊢
    repeat split at ann
    all_goals cases ann <;> simp_all
    all_goals split at active <;> simp_all
    all_goals split <;> rfl

theorem expression_leaf {fs deps r} (e : Expr) (valid : validExpr fs e)
    (nonadd : e.grain.risk ≠ .nonAdditive) {u : Occurrence}
    (mem : u ∈ expressionLineage deps r e) :
    ∃ n f, fs.find? (·.name == n) = some f ∧ f.grain.risk ≠ .nonAdditive ∧
      (e.grain.risk = .current → f.grain.risk = .current) ∧
      (∀ o ∈ f.grain.origins, o ∈ e.grain.origins) ∧ u ∈ deps n r := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) with
  | h e ih =>
    obtain ⟨ty,l,fl,g,t⟩ := e
    obtain ⟨ann,children⟩ := child_checks valid
    by_cases field : ∃ n, t = .field n
    · obtain ⟨n,rfl⟩ := field
      cases found : fs.find? (·.name == n) with
      | none => rw [validExpr.eq_def] at valid; simp [termType,found] at valid
      | some col =>
        simp [annotations,found] at ann
        obtain ⟨_,_,rfl⟩ := ann
        rw [expressionLineage] at mem
        simp [fieldRef] at mem
        exact ⟨n,col,found,nonadd,id,fun o ho => ho,mem⟩
    have ordinary : ∀ n, t ≠ .field n := fun n h => field ⟨n,h⟩
    have empty : fieldRef t = none := by cases t <;> simp_all [fieldRef]
    obtain ⟨ok,origEq⟩ := combined_annotation_nonadd ann ordinary nonadd
    rw [expressionLineage] at mem
    simp [empty] at mem
    obtain ⟨x,hx,hmem⟩ := mem
    have xnonadd := (nonadd_operands ok).1 x hx
    obtain ⟨n,col,found,fnonadd,fcur,fsub,hdep⟩ := ih x (smaller_operand hx) (children x hx) xnonadd hmem
    refine ⟨n,col,found,fnonadd,?_,?_,hdep⟩
    · intro hcur
      have ⟨opcur,_⟩ := combined_annotation ann ordinary hcur
      exact fcur ((current_operands opcur).1 x hx)
    · intro o ho
      change o ∈ g.origins
      rw [origEq,mem_orderedOrigins]
      exact List.mem_flatMap.mpr ⟨x,hx,fsub o ho⟩

theorem expression_origin_leaf {fs} (e : Expr) (valid : validExpr fs e)
    (nonadd : e.grain.risk ≠ .nonAdditive) {o : Origin} (ho : o ∈ e.grain.origins) :
    ∃ n f, fs.find? (·.name == n) = some f ∧ f.grain.risk ≠ .nonAdditive ∧
      (e.grain.risk = .current → f.grain.risk = .current) ∧
      o ∈ f.grain.origins ∧ ∀ o' ∈ f.grain.origins, o' ∈ e.grain.origins := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) with
  | h e ih =>
    obtain ⟨ty,l,fl,g,t⟩ := e
    obtain ⟨ann,children⟩ := child_checks valid
    by_cases field : ∃ n, t = .field n
    · obtain ⟨n,rfl⟩ := field
      cases found : fs.find? (·.name == n) with
      | none => rw [validExpr.eq_def] at valid; simp [termType,found] at valid
      | some col =>
        simp [annotations,found] at ann
        obtain ⟨_,_,rfl⟩ := ann
        exact ⟨n,col,found,nonadd,id,ho,fun o' h' => h'⟩
    have ordinary : ∀ n, t ≠ .field n := fun n h => field ⟨n,h⟩
    obtain ⟨ok,origEq⟩ := combined_annotation_nonadd ann ordinary nonadd
    change o ∈ g.origins at ho
    rw [origEq,mem_orderedOrigins] at ho
    obtain ⟨x,hx,hox⟩ := List.mem_flatMap.mp ho
    have xnonadd := (nonadd_operands ok).1 x hx
    obtain ⟨n,col,found,fnonadd,fcur,fmem,fsub⟩ := ih x (smaller_operand hx) (children x hx) xnonadd hox
    refine ⟨n,col,found,fnonadd,?_,fmem,?_⟩
    · intro hcur
      have ⟨opcur,_⟩ := combined_annotation ann ordinary hcur
      exact fcur ((current_operands opcur).1 x hx)
    · intro o' ho'
      change o' ∈ g.origins
      rw [origEq,mem_orderedOrigins]
      exact List.mem_flatMap.mpr ⟨x,hx,fsub o' ho'⟩

theorem zipIdx_nodup_from {α : Type} (xs : List α) (start : Nat) : (xs.zipIdx start).Nodup := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (start + 1)⟩
    simp only [List.mem_zipIdx_iff_le_and_getElem?_sub]
    intro h
    omega

theorem zipIdx_nodup {α : Type} (xs : List α) : xs.zipIdx.Nodup :=
  zipIdx_nodup_from xs 0

theorem expression_current {fs rows deps} (fields : currentFields fs rows deps)
    (aligned : alignedFields fs rows deps)
    (e : Expr) (valid : validExpr fs e) (active : e.grain.risk = .current) :
    carries e.grain rows.zipIdx (fun r => expressionLineage deps r e) := by
  obtain ⟨ty,l,fl,g,t⟩ := e
  obtain ⟨ann,_⟩ := child_checks valid
  by_cases field : ∃ n, t = .field n
  · obtain ⟨n,rfl⟩ := field
    cases found : fs.find? (·.name == n) with
    | none => rw [validExpr.eq_def] at valid; simp [termType,found] at valid
    | some col =>
      simp [annotations,found] at ann
      obtain ⟨_,_,rfl⟩ := ann
      have exp (r) : expressionLineage deps r (.e ty l fl col.grain (.field n)) = deps n r := by
        rw [expressionLineage]; simp [fieldRef]
      simpa only [exp,Expr.grain] using fields n col found active
  have ordinary : ∀ n, t ≠ .field n := fun n h => field ⟨n,h⟩
  have empty : fieldRef t = none := by cases t <;> simp_all [fieldRef]
  obtain ⟨ok,origEq⟩ := combined_annotation ann ordinary active
  have coh : coherentOrigins g.origins = true := by
    rw [origEq,coherentOrigins_ordered]
    exact (current_operands ok).2
  have nonadd : (Expr.e ty l fl g t).grain.risk ≠ .nonAdditive := by
    change g.risk ≠ .nonAdditive
    change g.risk = .current at active
    rw [active]
    decide
  refine ⟨?_,?_⟩
  · intro r hr u hu
    obtain ⟨n,col,found,_,fcur,fsub,hdep⟩ := expression_leaf (.e ty l fl g t) valid nonadd hu
    obtain ⟨o,ho,eq⟩ := (fields n col found (fcur active)).1 r hr u hdep
    exact ⟨o,fsub o ho,eq⟩
  · intro u
    apply unique_row_multiplicity (zipIdx_nodup rows) _ u
    · intro r _
      rw [expressionLineage]
      simp only [empty]
      exact eraseDups_count_le_one _ _
    · intro r1 hr1 r2 hr2 hu1 hu2
      obtain ⟨n1,c1,fd1,_,fc1,fs1,hd1⟩ := expression_leaf (.e ty l fl g t) valid nonadd hu1
      obtain ⟨n2,c2,fd2,_,fc2,fs2,hd2⟩ := expression_leaf (.e ty l fl g t) valid nonadd hu2
      have cur1 := fc1 active
      have cur2 := fc2 active
      obtain ⟨o1,ho1,eq1⟩ := (fields n1 c1 fd1 cur1).1 r1 hr1 u hd1
      obtain ⟨o2,ho2,eq2⟩ := (fields n2 c2 fd2 cur2).1 r2 hr2 u hd2
      have coh1 : coherentOrigins c1.grain.origins = true := coherentOrigins_subset fs1 coh
      have coh2 : coherentOrigins c2.grain.origins = true := coherentOrigins_subset fs2 coh
      have eqs : o1.stream = o2.stream :=
        coherentOrigins_iff.mp coh o1 (fs1 o1 ho1) o2 (fs2 o2 ho2) (eq1.trans eq2.symm)
      exact aligned n1 c1 n2 c2 fd1 fd2 cur1 cur2 coh1 coh2 o1 ho1 o2 ho2
        (eq1.trans eq2.symm) eqs r1 hr1 r2 hr2 u eq1.symm hd1 hd2

end DanaCore
