import DanaCore.SelectionLineage

namespace DanaCore

structure AnnotatedBag where
  ty : TableTy
  rows : Rows
  deps : Dependencies

def AnnotatedBag.good (b : AnnotatedBag) := currentFields b.ty.fields b.rows b.deps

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
  exact good _ _ found active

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

end DanaCore
