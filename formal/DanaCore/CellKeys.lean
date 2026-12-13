import DanaCore.PlanKeys

namespace DanaCore

theorem intact_key {k keep} (h : subsetNames k keep) : k ⊆ keep :=
  fun _ mem => List.contains_iff_mem.mp (List.all_eq_true.mp h _ mem)

theorem mapped_size {α β : Type} {xs : List α} {ys : List β} {f : α → Except Code β}
    (run : xs.mapM f = .ok ys) : ys.length = xs.length := by
  simpa using congrArg List.length (mapped_projection run (fun _ => ()) (fun _ => ()) (by simp))

theorem intact_mapM {ns out g xs ys keep} {f : List Value → Except Code (List Value)}
    (valid : grainHolds ns g xs) (run : xs.mapM f = .ok ys)
    (same : ∀ x ∈ xs, ∀ y, f x = .ok y → ∀ n ∈ keep, (out.zip y).lookup n = (ns.zip x).lookup n) :
    grainHolds out {g with keys := g.keys.filter (subsetNames · keep)} ys := by
  refine ⟨fun h => by rw [mapped_size run]; exact valid.1 h,?_⟩
  intro k hk
  obtain ⟨mem,sub⟩ := List.mem_filter.mp hk
  unfold keyUnique
  rw [mapped_projection run (project ns k) _ ?_]
  · exact valid.2 k mem
  intro x hx y h
  exact project_congr k fun n hn => same x hx y h n (intact_key sub hn)

theorem lookup_cells {ns : List String} {x y : List Value} {f : String × Value → Except Code Value}
    (size : x.length = ns.length) (run : (ns.zip x).mapM f = .ok y)
    (n : String) (same : ∀ v w, f (n,v) = .ok w → w = v) :
    (ns.zip y).lookup n = (ns.zip x).lookup n := by
  induction ns generalizing x y with
  | nil => simp
  | cons a ns ih =>
    cases x with
    | nil => simp at size
    | cons v vs =>
      rw [List.zip_cons_cons,List.mapM_cons] at run
      obtain ⟨w,h,run⟩ := ok_bind run
      obtain ⟨ws,tail,run⟩ := ok_bind run
      cases run
      by_cases eq : n = a
      · subst a; simp [same _ _ h]
      · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using ih (by simpa using size) tail

theorem pure_map (xs : List α) (f : α → β) :
    xs.mapM (fun x => Except.ok (ε := Code) (f x)) = .ok (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.mapM_cons,ih]; rfl

theorem redact_keys (j ns) : preservesKeys (.redact j ns) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,gx⟩ := prior j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  cases run
  rw [retain_names]
  let cell := fun (pair : String × Value) =>
    if ns.contains pair.1 then Value.mk ⟨.text,false⟩ (.text "[REDACTED]") else pair.2
  have names : ({q.ty with fields := q.ty.fields.map fun f => if ns.contains f.name then Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,tableOrigins q.ty (readAncestors p i j) i⟩ .raw else f} : TableTy).names = q.ty.names := by
    rw [TableTy.names,List.map_map]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply]
    split <;> rfl
  rw [names]
  apply intact_mapM (keep := q.ty.names.filter (!ns.contains ·)) gx
    (pure_map xs (fun x => (q.ty.names.zip x).map cell))
  intro x hx y eq n mem
  cases eq
  apply lookup_cells (row_width (tx.2 x hx)) (pure_map _ cell)
  have absent := (List.mem_filter.mp mem).2
  simp at absent
  simp [cell,absent]

theorem pseudo_keys (j n key version) : preservesKeys (.pseudonymize j n key version) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  rename_i q
  obtain ⟨ty,found⟩ := prior_found h
  obtain ⟨_,rows,_,_,hx,tx,gx⟩ := prior j _ ty
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  simp only [evalPlan,found,hx] at run
  rw [retain_names]
  have names (tags) : ({q.ty with fields := q.ty.fields.map (pseudoField n tags)} : TableTy).names = q.ty.names := by
    rw [TableTy.names,List.map_map]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply,pseudoField]
    split <;> rfl
  rw [names]
  apply intact_mapM (keep := q.ty.names.erase n) gx run
  intro x hm y eval m mem
  have ne : m ≠ n := by
    rintro rfl
    exact tx.1.not_mem_erase mem
  apply lookup_cells (row_width (tx.2 x hm)) eval
  simp [pseudonymCell,ne]
  intro v w h; cases h; rfl

end DanaCore

namespace DanaCore

theorem rebuilt_lookup (ns : List String) (values : List (String × Value))
    (present : ∀ n ∈ ns, ∃ v, values.lookup n = some v) (n) (mem : n ∈ ns) :
    (ns.zip (ns.filterMap (fun k => values.lookup k))).lookup n = values.lookup n := by
  induction ns with
  | nil => contradiction
  | cons a ns ih =>
    obtain ⟨v,h⟩ := present a List.mem_cons_self
    rw [List.filterMap_cons,h]
    by_cases eq : n = a
    · simp [eq,h]
    · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using
        ih (fun k hk => present k (List.mem_cons_of_mem _ hk)) (by simpa [eq] using mem)

theorem identity_value {fs row n e v} (bound : bindings fs row)
    (valid : validExpr fs e) (identity : identityAssignment n e)
    (run : evalExpr row e = .ok v) : row.lookup n = some v := by
  obtain ⟨ty,l,f,g,term⟩ := e
  cases term <;> try contradiction
  case field m =>
    change (m == n) = true at identity
    have same := beq_iff_eq.mp identity
    subst m
    rw [validExpr.eq_def] at valid
    simp only [Bool.and_eq_true,beq_iff_eq,termType] at valid
    cases found : fs.find? (·.name == n) with
    | none => simp [found] at valid
    | some field =>
      have tyEq := valid.1.1
      simp [found] at tyEq
      obtain ⟨⟨t,p⟩,lookup,ht,_⟩ := bound n field found
      change t = field.ty at ht
      subst t ty
      simp only [evalExpr.eq_def,lookup] at run
      cases run
      exact lookup

theorem unchanged_update {fs row} {xs : List NamedExpr} {updates n} (bound : bindings fs row)
    (valid : ∀ x ∈ xs, validExpr fs x.2 = true)
    (run : xs.mapM (updateValue row) = .ok updates)
    (intact : ((xs.lookup n).map (identityAssignment n)).getD true) :
    (updates ++ row).lookup n = row.lookup n := by
  induction xs generalizing updates with
  | nil => cases run; rfl
  | cons pair xs ih =>
    obtain ⟨k,e⟩ := pair
    rw [List.mapM_cons] at run
    obtain ⟨v,h,run⟩ := ok_bind run
    obtain ⟨vs,tail,run⟩ := ok_bind run
    cases run
    unfold updateValue at h
    obtain ⟨value,eval,h⟩ := ok_bind h
    cases h
    by_cases eq : n = k
    · subst k
      simp at intact
      simp [identity_value bound (valid _ List.mem_cons_self) intact eval]
    · simp only [List.lookup,beq_eq_false_iff_ne.mpr eq] at intact
      simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using
        ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) tail intact

theorem assigned_name {t reads i xs n f} (ok : assignedField t reads i xs n = .ok f) : f.name = n := by
  unfold assignedField at ok
  split at ok
  · exact lookup_name ok
  · split at ok
    · obtain ⟨_,_,ok⟩ := ok_bind ok
      cases ok; rfl
    · split at ok
      cases ok; rfl

theorem derived_lookup {t reads i xs fs x updates n}
    (typed : rowConforms t x)
    (valid : ∀ z ∈ xs, validExpr t.fields z.2 = true)
    (fields : (t.names ++ (xs.map Prod.fst).filter (!t.names.contains ·)).mapM (assignedField t reads i xs) = .ok fs)
    (values : xs.mapM (updateValue (t.names.zip x)) = .ok updates)
    (hn : n ∈ t.names) (intact : ((xs.lookup n).map (identityAssignment n)).getD true) :
    ((fs.map Field.name).zip ((fs.map Field.name).filterMap (fun k => (updates ++ t.names.zip x).lookup k))).lookup n =
      (t.names.zip x).lookup n := by
  have names := mapped_projection fields id Field.name (fun _ _ _ h => assigned_name h)
  rw [List.map_id] at names
  have present : ∀ a ∈ fs.map Field.name, ∃ v, (updates ++ t.names.zip x).lookup a = some v := by
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    obtain ⟨m,_,field⟩ := mapped_ok fields f hf
    obtain ⟨v,hv,_⟩ := assigned_value _ _ _ _ _ _ _ _ typed
      valid values field
    exact ⟨v,hv⟩
  have found : n ∈ fs.map Field.name := by rw [names]; exact List.mem_append_left _ hn
  exact (rebuilt_lookup _ _ present n found).trans
    (unchanged_update (aligned_bindings typed) valid values intact)

theorem derive_keys (j assignments) : preservesKeys (.derive j assignments) := by
  intro p i ctx t inputs bags perms macs ys _ prior _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,tx,gx⟩ := prior j _ h
  unfold deriveType at check
  obtain ⟨_,valid,check⟩ := ok_bind check
  obtain ⟨fs,fields,check⟩ := ok_bind check
  cases check
  simp [require] at valid
  simp only [evalPlan,hq,hx,retain_names] at run
  rw [retain_names]
  let keep := q.ty.names.filter fun n => ((assignments.lookup n).map (identityAssignment n)).getD true
  apply intact_mapM (keep := keep) gx run
  intro x hx y eval n mem
  obtain ⟨updates,values,eval⟩ := ok_bind eval
  cases eval
  obtain ⟨hn,intact⟩ := List.mem_filter.mp mem
  exact derived_lookup (tx.2 x hx) (fun z hz => valid.2.2 z.1 z.2 hz) fields values hn intact

end DanaCore
