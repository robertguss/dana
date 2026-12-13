import DanaCore.SelectionLineage

namespace DanaCore

structure AnnotatedBag where
  ty : TableTy
  rows : Rows
  deps : Dependencies

def AnnotatedBag.good (b : AnnotatedBag) :=
  currentFields b.ty.fields b.rows b.deps ∧ alignedFields b.ty.fields b.rows b.deps

def emptyDeps : Dependencies := fun _ _ => []

def through (xs : List IndexedRow) (deps : Dependencies) : Dependencies :=
  fun n => atRow xs (deps n)

def groupDeps (b : AnnotatedBag) (j : Nat) (ns : List String) (aggs : List NamedAgg) : Dependencies :=
  fun n => atRow (indexedPartitions b.ty.names ns b.rows) fun group =>
    match aggs.lookup n with
    | some a => groupLineage b.ty j b.deps a group
    | none => group.2.flatMap (b.deps n)

def widerDeps (b : AnnotatedBag) (n v : String) (cols : List String) : Dependencies :=
  let keep := b.ty.names.filter (fun x => x != n && x != v)
  let keys := firstPer id (b.rows.map (project b.ty.names keep))
  fun field => atRow keys fun k =>
    let group := b.rows.zipIdx.filter fun x => project b.ty.names keep x.1 == k
    if cols.contains field then
      (group.filter fun x => (project b.ty.names [n] x.1).map Value.payload == [.text field]).flatMap (b.deps v)
    else group.flatMap (b.deps field)

def longerDeps (b : AnnotatedBag) (i : Nat) (cols : List String) (n v : String) : Dependencies :=
  let copies := b.rows.zipIdx.flatMap fun x => cols.map (x,·)
  fun field => if field == n then baseOccurrence i else
    atRow copies fun pair => b.deps (if field == v then pair.2 else field) pair.1

def joinDeps (a b : AnnotatedBag) (kind : Kind) (ns : List String) : Dependencies :=
  fun n => atRow (matchRows kind a.ty b.ty ns a.rows b.rows)
    (if a.ty.names.contains n then fromLeft (a.deps n) else fromRight (b.deps n))

def assignedDeps (b : AnnotatedBag) (i : Nat) (xs : List NamedExpr) : Dependencies :=
  fun n => atRow b.rows.zipIdx (match xs.lookup n with
    | none => b.deps n
    | some e => if identityAssignment n e then b.deps n else materialized i b.deps (some e))

def maskIndices (drop : Bool) (flags : List (List Bool)) (rows : Rows) :=
  rows.zipIdx.filter fun x => !(drop && flags.any (fun xs => xs[x.2]?.getD false))

def suppressedDeps (p : Program) (prior : Nat → AnnotatedBag) (j k : Nat) (person : String)
    (drop : Bool) : Dependencies :=
  match p.plans[j]?.map Plan.op with
  | some (.summarize base ns aggs) =>
    let b := prior base
    let q := prior j
    match suppressionFlags b.ty ns aggs b.rows q.rows k person with
    | .ok flags => through (maskIndices drop flags q.rows) q.deps
    | .error _ => emptyDeps
  | _ => emptyDeps

def planDeps (p : Program) (i : Nat) (op : Op) (perms : List Permutation)
    (prior : Nat → AnnotatedBag) : Dependencies :=
  match op with
  | .read j arm => fun _ => baseOccurrence ((introIndex p j arm).getD i)
  | .where j _ | .limit j _ | .sort j _ | .distinct j | .dedupe j _ | .shuffle j | .declassify j .. =>
    let b := prior j
    through (selectedIndices i op b.ty b.rows perms) b.deps
  | .rename j pairs =>
    let b := prior j
    fun n => b.deps ((pairs.lookup n).getD n)
  | .select j _ | .drop j _ | .pseudonymize j .. =>
    let b := prior j
    through b.rows.zipIdx b.deps
  | .redact j ns =>
    let b := prior j
    fun n => if ns.contains n then baseOccurrence i else through b.rows.zipIdx b.deps n
  | .derive j xs => assignedDeps (prior j) i xs
  | .join kind a b ns => joinDeps (prior a) (prior b) kind ns
  | .union a b =>
    let x := prior a
    let y := prior b
    fun n => atRow (x.rows.zipIdx.map (x.deps n) ++ y.rows.zipIdx.map (y.deps n)) id
  | .longer j cols n v => longerDeps (prior j) i cols n v
  | .wider j n v cols => widerDeps (prior j) n v cols
  | .summarize j ns aggs => groupDeps (prior j) j ns aggs
  | .window j ns os ws =>
    let b := prior j
    fun n => match ws.lookup n with
      | none => through b.rows.zipIdx b.deps n
      | some w => atRow b.rows.zipIdx fun r =>
        let sorted := windowOrder b.ty ns os b.rows r.1
        let k := sorted.findIdx (·.2 == r.2)
        let frame := match w with
          | .runningSum _ => actualFrame b.ty ns os b.rows r none
          | .rollingMean _ width => actualFrame b.ty ns os b.rows r (some width)
          | .lag _ => if k == 0 then [] else sorted[k-1]?.toList
          | .lead _ => sorted[k+1]?.toList
          | .rank | .rowNumber => []
        frame.flatMap (materialized j b.deps w.arg)
  | .groups j k person mode => suppressedDeps p prior j k person (mode == .drop)
  | .cells j k person _ => suppressedDeps p prior j k person false

theorem carries_origins {g h : ColGrain} {xs : List α} {lineage}
    (valid : carries g xs lineage)
    (sub : ∀ o ∈ g.origins, ∃ v ∈ h.origins, v.plan = o.plan) : carries h xs lineage := by
  refine ⟨?_,valid.2⟩
  intro x hx u hu
  obtain ⟨o,ho,eq⟩ := valid.1 x hx u hu
  obtain ⟨v,hv,same⟩ := sub o ho
  exact ⟨v,hv,same.trans eq⟩

theorem current_members {fs rows deps} :
    currentFields fs rows deps ↔
    (∀ f, fs.find? (·.name == f.name) = some f → f.grain.risk = .current →
      carries f.grain rows.zipIdx (deps f.name)) := by
  refine ⟨fun h f => h _ f,?_⟩
  intro h n f found
  have eq : f.name = n := by simpa using List.find?_some found
  subst n
  exact h f found

theorem field_current {b : AnnotatedBag} (typed : typedBag b.ty b.rows) (good : b.good)
    {f} (mem : f ∈ b.ty.fields) (active : f.grain.risk = .current) :
    carries f.grain b.rows.zipIdx (b.deps f.name) := by
  have lookup := unique_lookup _ typed.1 f mem
  unfold TableTy.lookup at lookup
  split at lookup <;> try contradiction
  rename_i found
  cases lookup
  exact good.1 _ _ found active

theorem current_of_members {fs rows deps}
    (valid : ∀ f ∈ fs, f.grain.risk = .current → carries f.grain rows.zipIdx (deps f.name)) :
    currentFields fs rows deps :=
  current_members.mpr fun f h => valid f (List.mem_of_find?_eq_some h)

theorem retained_current {t : TableTy} {ns rows deps}
    (valid : ∀ f ∈ t.fields, f.grain.risk = .current → carries f.grain rows.zipIdx (deps f.name)) :
    currentFields (retain t ns).fields rows deps := by
  apply current_of_members
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  intro active
  apply carries_origins (valid x hx active)
  intro o ho
  refine ⟨_,List.mem_mergeSort.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem ho)),?_⟩
  split <;> rfl

def readSourceRows (p : Program) (inputs : Array (Rows × Rows)) (d : Nat) : Option (TableTy × Rows) :=
  match p.plans[d]? with
  | some ⟨t, .read j .ok⟩ => inputs[j]?.map fun pair => (t, pair.1)
  | _ => none

def streamSpec (p : Program) (inputs : Array (Rows × Rows)) (i : Nat) (b : AnnotatedBag)
    (S : Nat → Nat → IndexedRow → Occurrence → Prop) : Prop :=
  (∀ f ∈ b.ty.fields, f.grain.risk ≠ .nonAdditive →
    ∀ r ∈ b.rows.zipIdx, ∀ u ∈ b.deps f.name r,
      ∃ o ∈ f.grain.origins, o.plan = u.domain ∧ S o.plan o.stream r u) ∧
  (∀ f ∈ b.ty.fields, f.grain.risk = .current → coherentOrigins f.grain.origins = true →
    ∀ o ∈ f.grain.origins, ∀ r1 ∈ b.rows.zipIdx, ∀ r2 ∈ b.rows.zipIdx, ∀ u,
      u.domain = o.plan → u ∈ b.deps f.name r1 → S o.plan o.stream r1 u → S o.plan o.stream r2 u → r1 = r2) ∧
  (∀ f ∈ b.ty.fields, f.grain.risk ≠ .nonAdditive → coherentOrigins f.grain.origins = true →
    ∀ d fuel key origKey, certifiedPath p d fuel i f.name key = some (d, origKey) →
    ∀ o ∈ f.grain.origins, ∀ r ∈ b.rows.zipIdx, ∀ u,
      u.domain = d → S d o.stream r u →
      ∃ t rows srcRow, readSourceRows p inputs d = some (t, rows) ∧
        rows[u.index]? = some srcRow ∧
        (project b.ty.names key r.1).map Value.payload =
          (project t.names origKey srcRow).map Value.payload) ∧
  (∀ d s r u, r ∈ b.rows.zipIdx → S d s r u → d ≤ i ∧ (d = i → s = 0 ∧ u = ⟨i, r.2⟩))

theorem streamSpec_aligned {p inputs i b S} (spec : streamSpec p inputs i b S) :
    alignedFields b.ty.fields b.rows b.deps := by
  intro n1 f1 n2 f2 fd1 fd2 cur1 cur2 coh1 coh2 o1 ho1 o2 ho2 eqp eqs r1 hr1 r2 hr2 u equ hu1 hu2
  have eq1 : f1.name = n1 := by simpa using List.find?_some fd1
  have eq2 : f2.name = n2 := by simpa using List.find?_some fd2
  subst eq1 eq2
  have non1 : f1.grain.risk ≠ .nonAdditive := by rw [cur1]; decide
  have non2 : f2.grain.risk ≠ .nonAdditive := by rw [cur2]; decide
  obtain ⟨o1',ho1',ep1,hs1⟩ := spec.1 f1 (List.mem_of_find?_eq_some fd1) non1 r1 hr1 u hu1
  obtain ⟨o2',ho2',ep2,hs2⟩ := spec.1 f2 (List.mem_of_find?_eq_some fd2) non2 r2 hr2 u hu2
  have s1 : o1'.stream = o1.stream :=
    coherentOrigins_iff.mp coh1 o1' ho1' o1 ho1 (ep1.trans equ)
  have s2 : o2'.stream = o2.stream :=
    coherentOrigins_iff.mp coh2 o2' ho2' o2 ho2 (ep2.trans (equ.trans eqp))
  have hs1' : S o1.plan o1.stream r1 u := by rwa [← equ,← ep1,← s1]
  have hs2' : S o1.plan o1.stream r2 u := by rwa [eqp,← (equ.trans eqp),← ep2,eqs,← s2]
  exact spec.2.1 f1 (List.mem_of_find?_eq_some fd1) cur1 coh1 o1 ho1 r1 hr1 r2 hr2 u equ hu1 hs1' hs2'

theorem streamSpec_eq_fields {p inputs i u t rows deps S} (eq : t.fields = u.fields)
    (spec : streamSpec p inputs i ⟨u,rows,deps⟩ S) :
    streamSpec p inputs i ⟨t,rows,deps⟩ S := by
  have names : t.names = u.names := congrArg (List.map Field.name) eq
  exact ⟨by simpa [eq] using spec.1,by simpa [eq] using spec.2.1,
    by simpa [eq,names] using spec.2.2.1,spec.2.2.2⟩

theorem disjointPlans_iff {a b : List Origin} :
    disjointPlans a b = true ↔ ∀ o1 ∈ a, ∀ o2 ∈ b, o1.plan ≠ o2.plan := by
  unfold disjointPlans
  simp only [Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro h o1 h1 o2 h2 eq
    have h1' := h o1 h1
    simp only [List.any_eq_true,beq_iff_eq] at h1'
    exact h1' ⟨o2,h2,eq⟩
  · intro h o1 h1
    simp only [List.any_eq_true,beq_iff_eq]
    rintro ⟨o2,h2,eq⟩
    exact h o1 h1 o2 h2 eq

theorem foldl_max_ge (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun m x => Nat.max m (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f x)) (ih _)

theorem foldl_max_mem {xs : List α} {f : α → Nat} {init : Nat} {x : α} (hx : x ∈ xs) :
    f x ≤ xs.foldl (fun m y => Nat.max m (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl|ht
    · exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge xs f _)
    · exact ih ht

theorem nextStream_gt {t : TableTy} {f : Field} (hf : f ∈ t.fields) {o : Origin} (ho : o ∈ f.grain.origins) :
    o.stream < nextStream t := by
  unfold nextStream
  have step : ∀ (fs : List Field) (init : Nat),
      init ≤ fs.foldl (fun acc f => f.grain.origins.foldl (fun m o => Nat.max m (o.stream + 1)) acc) init := by
    intro fs
    induction fs with
    | nil => intro init; exact Nat.le_refl _
    | cons a fs ih =>
      intro init
      simp only [List.foldl_cons]
      exact Nat.le_trans (foldl_max_ge a.grain.origins (fun o => o.stream + 1) init) (ih _)
  have mem : ∀ (fs : List Field) (init : Nat), f ∈ fs →
      o.stream + 1 ≤ fs.foldl (fun acc f => f.grain.origins.foldl (fun m o => Nat.max m (o.stream + 1)) acc) init := by
    intro fs
    induction fs with
    | nil => intro _ h; cases h
    | cons a fs ih =>
      intro init h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl|ht
      · exact Nat.le_trans (foldl_max_mem (f := fun o => o.stream + 1) ho) (step fs _)
      · exact ih _ ht
  exact mem t.fields 0 hf

theorem mem_shiftOrigins {shift : Nat} {g : ColGrain} {o : Origin} :
    o ∈ (shiftOrigins shift g).origins ↔ ∃ o' ∈ g.origins, o = {o' with stream := o'.stream + shift} := by
  unfold shiftOrigins
  rw [mem_orderedOrigins,List.mem_map]
  exact ⟨fun ⟨o',h,eq⟩ => ⟨o',h,eq.symm⟩,fun ⟨o',h,eq⟩ => ⟨o',h,eq.symm⟩⟩

theorem coherentOrigins_shift {shift : Nat} {g : ColGrain} :
    coherentOrigins (shiftOrigins shift g).origins = coherentOrigins g.origins := by
  apply Bool.eq_iff_iff.mpr
  simp only [coherentOrigins_iff,mem_shiftOrigins]
  constructor
  · intro h o1 h1 o2 h2 eq
    have := h _ ⟨o1,h1,rfl⟩ _ ⟨o2,h2,rfl⟩ eq
    dsimp only at this
    omega
  · rintro h _ ⟨o1,h1,rfl⟩ _ ⟨o2,h2,rfl⟩ eq
    dsimp only at eq ⊢
    rw [h o1 h1 o2 h2 eq]

theorem distinctStreams_mem {fs : List Field} {f : Field} (hf : f ∈ fs) {o : Origin} (ho : o ∈ f.grain.origins) :
    o.stream ∈ distinctStreams fs := by
  unfold distinctStreams
  rw [List.mem_mergeSort,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨f,hf,List.mem_map.mpr ⟨o,ho,rfl⟩⟩

theorem distinctStreams_nodup (fs : List Field) : (distinctStreams fs).Nodup := by
  unfold distinctStreams
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (eraseDups_nodup _)

theorem idxOf_inj {xs : List Nat} {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs)
    (eq : xs.idxOf a = xs.idxOf b) : a = b := by
  have la : xs.idxOf a < xs.length := List.idxOf_lt_length_iff.mpr ha
  have lb : xs.idxOf b < xs.length := List.idxOf_lt_length_iff.mpr hb
  have ga : xs[xs.idxOf a]'la = a := List.getElem_idxOf la
  have gb : xs[xs.idxOf b]'lb = b := List.getElem_idxOf lb
  rw [← ga,← gb]
  congr 1

theorem mem_canonicalizeField_origins {streams : List Nat} {f : Field} {o : Origin} :
    o ∈ (canonicalizeField streams f).grain.origins ↔
      ∃ o' ∈ f.grain.origins, o = {o' with stream := streams.idxOf o'.stream} := by
  unfold canonicalizeField
  simp only [mem_orderedOrigins,List.mem_map]
  exact ⟨fun ⟨o',h,eq⟩ => ⟨o',h,eq.symm⟩,fun ⟨o',h,eq⟩ => ⟨o',h,eq.symm⟩⟩

theorem coherentOrigins_canonicalize {streams : List Nat} {f : Field}
    (sub : ∀ o ∈ f.grain.origins, o.stream ∈ streams) :
    coherentOrigins (canonicalizeField streams f).grain.origins = coherentOrigins f.grain.origins := by
  apply Bool.eq_iff_iff.mpr
  simp only [coherentOrigins_iff,mem_canonicalizeField_origins]
  constructor
  · intro h o1 h1 o2 h2 eq
    have := h _ ⟨o1,h1,rfl⟩ _ ⟨o2,h2,rfl⟩ eq
    dsimp only at this
    exact idxOf_inj (sub o1 h1) (sub o2 h2) this
  · rintro h _ ⟨o1,h1,rfl⟩ _ ⟨o2,h2,rfl⟩ eq
    dsimp only at eq ⊢
    rw [h o1 h1 o2 h2 eq]

end DanaCore
