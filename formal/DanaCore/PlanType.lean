import DanaCore.Aggregate

namespace DanaCore

def TableTy.names (t : TableTy) := t.fields.map Field.name
def TableTy.axes (t : TableTy) := t.membership.join t.order
def TableTy.both (t : TableTy) (l : Label) := {t with membership := l, order := l}
def TableTy.lookup (t : TableTy) (n : String) : Except Code Field :=
  match t.fields.find? (·.name == n) with | some f => .ok f | none => .error .invalid
def TableTy.labels (t : TableTy) (ns : List String) : Except Code Label := do
  require ns.Nodup
  ns.foldlM (fun l n => do return l.join (← t.lookup n).label) bottom
def Order.name : Order → String | .asc n | .desc n => n
def Kind.outer : Kind → Bool | .leftOne | .leftMany | .leftManyToOne => true | _ => false
def subsetNames (a b : List String) := a.all b.contains
def Grain.covers (g : Grain) (ns : List String) := g.singleton || g.keys.any (subsetNames · ns)
def normalize (g : Grain) : Grain :=
  if g.singleton || g.keys.contains [] then ⟨[[]],true⟩ else
  let keys := (g.keys.map fun k => k.eraseDups.mergeSort).eraseDups
  let minimal := keys.filter fun k => !(keys.any fun j => j.length < k.length && subsetNames j k)
  ⟨minimal.mergeSort (fun a b => encode a ≤ encode b),false⟩
def orderedOrigins (xs : List Origin) := xs.eraseDups.mergeSort (fun a b => encode a ≤ encode b)
def disjointPlans (a b : List Origin) : Bool :=
  !a.any fun o => b.any fun p => o.plan == p.plan
def nextStream (t : TableTy) : Nat :=
  t.fields.foldl (fun acc f => f.grain.origins.foldl (fun m o => Nat.max m (o.stream + 1)) acc) 0
def shiftOrigins (shift : Nat) (g : ColGrain) : ColGrain :=
  {g with origins := orderedOrigins (g.origins.map fun o => {o with stream := o.stream + shift})}
def distinctStreams (fs : List Field) : List Nat :=
  ((fs.flatMap fun f => f.grain.origins.map Origin.stream).eraseDups).mergeSort (· ≤ ·)
def canonicalizeField (streams : List Nat) (f : Field) : Field :=
  let remap := fun (o : Origin) => {o with stream := streams.idxOf o.stream}
  {f with grain := {f.grain with origins := orderedOrigins (f.grain.origins.map remap)}}
def canonicalizeFields (fs : List Field) : List Field :=
  fs.map (canonicalizeField (distinctStreams fs))
def ColGrain.fan (g : ColGrain) := {g with risk := worst g.risk .fannedOut}
def ColGrain.merge (a b : ColGrain) : ColGrain :=
  ⟨worst a.risk b.risk,orderedOrigins (a.origins ++ b.origins)⟩
def retain (t : TableTy) (ns : List String) : TableTy :=
  let keep := fun (o : Origin) => if subsetNames o.determinant ns then o else {o with determinant := []}
  let fields := t.fields.map fun f =>
    {f with grain := {f.grain with origins := orderedOrigins (f.grain.origins.map keep)}}
  {t with fields,grain := {t.grain with keys := t.grain.keys.filter (subsetNames · ns)}}

def leftJoinField (b : TableTy) (shift : Nat) (ns : List String) (left right : Bool) (f : Field) : Field :=
  let g := if right then f.grain else f.grain.fan
  if ns.contains f.name then
    match b.lookup f.name with
    | .error _ => f
    | .ok other =>
      let merged := g.merge (shiftOrigins shift other.grain)
      {f with label := f.label.join other.label,grain := if left then merged else merged.fan}
  else {f with grain := g}

def rightJoinField (shift : Nat) (outer left : Bool) (d : Label) (f : Field) : Field :=
  let shifted := shiftOrigins shift f.grain
  {f with grain := if left then shifted else shifted.fan,ty := ⟨f.ty.base,outer || f.ty.nullable⟩, label := if outer then f.label.join d else f.label}

def joinFields (kind : Kind) (a b : TableTy) (ns : List String) (d : Label) :=
  if kind == .semi || kind == .anti then a.fields else
  let shift := nextStream a
  a.fields.map (leftJoinField b shift ns (a.grain.covers ns) (b.grain.covers ns)) ++
    (b.fields.filter fun f => !ns.contains f.name).map (rightJoinField shift kind.outer (a.grain.covers ns) d)

def joinGrain (kind : Kind) (a b : TableTy) (ns : List String) : Except Code Grain :=
  if kind == .semi || kind == .anti then pure a.grain else do
    let left := a.grain.covers ns
    let right := b.grain.covers ns
    require (match kind with
      | .one | .leftOne => left && right
      | .many | .leftMany => left
      | _ => right)
    let rest := b.fields.filter fun f => !ns.contains f.name
    require (rest.all fun f => !a.names.contains f.name)
    let keys := (if right then a.grain.keys else []) ++ (if left && !kind.outer then b.grain.keys else []) ++
      a.grain.keys.flatMap (fun l => b.grain.keys.map (l ++ ·))
    pure (Grain.mk keys ((a.grain.singleton && right) || (!kind.outer && b.grain.singleton && left)))

def joinType (kind : Kind) (a b : TableTy) (ns : List String) : Except Code TableTy := do
  require (!ns.isEmpty)
  let d := ((a.axes.join b.axes).join (← a.labels ns)).join (← b.labels ns)
  for n in ns do require ((← a.lookup n).ty.base == (← b.lookup n).ty.base)
  let t := {(a.both d) with outcome := a.outcome.join b.outcome}
  let grain ← joinGrain kind a b ns
  return {t with fields := canonicalizeFields (joinFields kind a b ns d), grain}

def tableOrigins (t : TableTy) (reads : List Nat) (freshPlan : Nat) : List Origin :=
  let inherited := t.fields.flatMap fun f =>
    f.grain.origins.map fun o => Origin.mk o.plan o.stream []
  let seenPlans := inherited.map Origin.plan
  let missing := (reads.filter fun r => !seenPlans.contains r).map fun r => Origin.mk r 0 []
  orderedOrigins (Origin.mk freshPlan 0 [] :: (inherited ++ missing))

def measureOrigins (t : TableTy) (reads : List Nat) (i : Nat) (arg : Option Expr) :=
  let origins := (arg.map fun e => e.grain.origins).getD []
  if origins.isEmpty then tableOrigins t reads i else origins

def measureLabel (d : Label) (arg : Option Expr) :=
  match arg with | none => d | some e => d.join e.label

def measureFailure (l : Label) (arg : Option Expr) :=
  match arg with | none => l | some e => l.join e.failure

def summaryField (t : TableTy) (reads : List Nat) (j : Nat) (d : Label) (x : NamedAgg) : Field :=
  let (n,a) := x
  let risk := match a with | .sum _ | .count | .countIf _ => Risk.current | _ => .nonAdditive
  ⟨n,a.output,measureLabel d a.arg,⟨risk,measureOrigins t reads j a.measureArg⟩,.raw⟩

def summaryType (t : TableTy) (reads : List Nat) (j : Nat) (ns : List String) (aggs : List NamedAgg) : Except Code TableTy := do
  require (!aggs.isEmpty)
  let d := t.axes.join (← t.labels ns)
  let axis := if ns.isEmpty then bottom else d
  let keys ← ns.mapM t.lookup
  require (aggs.all fun x => (x.2.checkedType t).isOk)
  let fields := keys.map (fun f => {f with label := f.label.join d}) ++ aggs.map (summaryField t reads j d)
  let outcome := aggs.foldl (fun l x =>
    let next := measureFailure l x.2.arg
    match x.2 with | .min _ | .max _ => next | _ => next.join (measureLabel d x.2.arg)) t.outcome
  return retain ⟨fields,axis,axis,⟨ns::t.grain.keys,ns.isEmpty || t.grain.singleton⟩,outcome⟩ ns

def Win.arg : Win → Option Expr
  | .lag e | .lead e | .runningSum e | .rollingMean e _ => some e
  | _ => none

def Win.output : Win → ScalarTy
  | .lag e | .lead e => ⟨e.ty.base,true⟩
  | .rowNumber | .rank => ⟨.int,false⟩
  | .runningSum e => (Agg.sum e).output
  | .rollingMean e _ => (Agg.mean e).output

def Win.allowed (t : TableTy) (w : Win) : Bool :=
  w.arg.all (validExpr t.fields) && match w with
  | .runningSum e => (Agg.sum e).allowed
  | .rollingMean e n => n > 0 && (Agg.mean e).allowed
  | _ => true

def windowField (t : TableTy) (reads : List Nat) (i : Nat) (d : Label) (x : NamedWin) : Field :=
  ⟨x.1,x.2.output,measureLabel d x.2.arg,⟨.nonAdditive,measureOrigins t reads i x.2.arg⟩,.raw⟩

def windowType (t : TableTy) (reads : List Nat) (i : Nat) (ns : List String) (orders : List Order)
    (wins : List NamedWin) : Except Code TableTy := do
  require (!orders.isEmpty && !wins.isEmpty)
  let d := (t.axes.join (← t.labels ns)).join (← t.labels (orders.map Order.name))
  require (wins.all fun x => x.2.allowed t)
  let fields := t.fields ++ wins.map (windowField t reads i d)
  let outcome := wins.foldl (fun l x =>
    let next := measureFailure l x.2.arg
    match x.2 with
    | .lag _ | .lead _ => next
    | _ => next.join (measureLabel d x.2.arg)) t.outcome
  return {t with fields,outcome}

def widerType (t : TableTy) (n v : String) (cols : List String) : Except Code TableTy := do
  let name ← t.lookup n
  let value ← t.lookup v
  require (n != v && !cols.isEmpty && name.ty == ⟨.text,false⟩)
  let kept := t.fields.filter (fun f => f.name != n && f.name != v)
  let ns := kept.map Field.name
  let d := (t.axes.join (← t.labels ns)).join name.label
  let fields := kept.map (fun f => {f with label := f.label.join d}) ++
    cols.map (fun c => Field.mk c ⟨value.ty.base,true⟩ (value.label.join d) value.grain .raw)
  return retain ⟨fields,d,d,⟨[ns],ns.isEmpty⟩,t.outcome.join d⟩ ns

def longerType (t : TableTy) (reads : List Nat) (i : Nat) (cols : List String) (n v : String) : Except Code TableTy := do
  let some c := cols.head? | throw .invalid
  let first ← t.lookup c
  let stacked ← cols.mapM t.lookup
  require (stacked.all (fun f => f.ty == first.ty))
  let g := stacked.foldl (fun g f => g.merge f.grain) {first.grain with risk := Risk.nonAdditive}
  let kept := (t.fields.filter (fun f => !cols.contains f.name)).map fun f => {f with grain := f.grain.fan}
  let fields := kept ++ [⟨n,⟨.text,false⟩,bottom,⟨.current,tableOrigins t reads i⟩,.raw⟩,⟨v,first.ty,← t.labels cols,g,.raw⟩]
  let out := retain {t with fields} (kept.map Field.name)
  return {out with grain := ⟨out.grain.keys.map (· ++ [n]),out.grain.singleton && cols.length == 1⟩}

def TableTy.all (t : TableTy) := t.fields.foldl (fun l f => l.join f.label) t.axes

def certified (p : Program) : Nat → Nat → String → Bool
  | 0,_,_ => false
  | fuel+1,i,n =>
    let recur := certified p fuel
    match p.plans[i]?.map Plan.op with
    | some (.read j .ok) => (p.sources[j]?.map fun s =>
        s.columns.any (fun c => c.name == n && c.person && !c.ty.nullable)).getD false
    | some (.rename j pairs) => match pairs.find? (·.1 == n) with
      | some (_,old) => recur j old
      | none => !pairs.any (·.2 == n) && recur j n
    | some (.derive j xs) => match xs.lookup n with
      | none => recur j n
      | some (.e _ _ _ _ (.field old)) => recur j old
      | _ => false
    | some (.select j ns) => ns.contains n && recur j n
    | some (.summarize j ns _) => ns.contains n && recur j n
    | some (.drop j ns) => !ns.contains n && recur j n
    | some (.window j _ _ ws) => !ws.any (·.1 == n) && recur j n
    | some (.where j _) | some (.sort j _)
    | some (.limit j _) | some (.distinct j) | some (.dedupe j _) | some (.shuffle j)
    | some (.declassify j ..) => recur j n
    | some (.redact j ns) => !ns.contains n && recur j n
    | some (.pseudonymize j x ..) => x != n && recur j n
    | some (.join k a b _) =>
      if (p.plans[a]?.map (fun q => q.ty.names.contains n)).getD false then recur a n
      else !k.outer && recur b n
    | _ => false

def Op.parents : Op → List Nat
  | .read .. => []
  | .join _ a b _ | .union a b => [a,b]
  | .where j .. | .select j .. | .drop j .. | .rename j .. | .derive j ..
  | .sort j .. | .limit j .. | .distinct j | .dedupe j .. | .summarize j ..
  | .window j .. | .wider j .. | .longer j .. | .redact j .. | .pseudonymize j ..
  | .groups j .. | .cells j .. | .shuffle j | .declassify j .. => [j]

mutual
def decimalCol (p : Program) : Nat → Nat → String → Bool
  | 0,_,_ => false
  | fuel+1,i,n =>
    match p.plans[i]?.map Plan.op with
    | some (.read j .ok) => (p.sources[j]?.map fun s =>
        s.columns.any (fun c => c.name == n && c.ty.base == .decimal)).getD false
    | some (.derive j xs) => match xs.lookup n with
      | some e => decimalExpr p fuel j e
      | none => decimalCol p fuel j n
    | some (.rename j pairs) => match pairs.lookup n with
      | some old => decimalCol p fuel j old
      | none => !pairs.any (·.2 == n) && decimalCol p fuel j n
    | some (.select j ns) => ns.contains n && decimalCol p fuel j n
    | some (.drop j ns) | some (.redact j ns) => !ns.contains n && decimalCol p fuel j n
    | some (.window j _ _ ws) => !ws.any (·.1 == n) && decimalCol p fuel j n
    | some (.pseudonymize j x ..) => x != n && decimalCol p fuel j n
    | some (.join _ a b _) =>
      if (p.plans[a]?.map (fun q => q.ty.names.contains n)).getD false then decimalCol p fuel a n else decimalCol p fuel b n
    | some (.union a b) => decimalCol p fuel a n && decimalCol p fuel b n
    | some (.summarize j ns aggs) =>
      if ns.contains n then decimalCol p fuel j n
      else match aggs.lookup n with
        | some agg => (agg.arg.map (decimalExpr p fuel j)).getD false
        | none => false
    | some (.where j _) | some (.sort j _) | some (.limit j _) | some (.distinct j)
    | some (.dedupe j _) | some (.shuffle j) | some (.declassify j ..) => decimalCol p fuel j n
    | _ => false

def decimalExpr (p : Program) (fuel i : Nat) : Expr → Bool
  | .e _ _ _ _ (.field n) => decimalCol p fuel i n
  | .e _ _ _ _ (.un .neg x) | .e _ _ _ _ (.round x _) => decimalExpr p fuel i x
  | _ => false
end

def generalized (p : Program) : Nat → Nat → String → Bool
  | 0,_,_ => false
  | fuel+1,i,n =>
    let recur := generalized p fuel
    match p.plans[i]?.map Plan.op with
    | some (.derive j xs) => match xs.lookup n with
      | none => recur j n
      | some (.e _ _ _ _ (.field old)) => old == n && recur j n
      | some (.e _ _ _ _ (.bucket _ w)) => w > 1
      | some (.e _ _ _ _ (.round x scale)) => scale < 18 && decimalExpr p p.plans.length j x
      | some (.e _ _ _ _ (.un .coarsen _)) => true
      | _ => false
    | some (.rename j pairs) => match pairs.lookup n with
      | some old => recur j old
      | none => !pairs.any (·.2 == n) && recur j n
    | some (.select j ns) => ns.contains n && recur j n
    | some (.summarize j ns _) => ns.contains n && recur j n
    | some (.drop j ns) | some (.redact j ns) => !ns.contains n && recur j n
    | some (.window j _ _ ws) => !ws.any (·.1 == n) && recur j n
    | some (.pseudonymize j x ..) => x != n && recur j n
    | some (.join _ a b _) =>
      if (p.plans[a]?.map (fun q => q.ty.names.contains n)).getD false then recur a n else recur b n
    | some op => match op.parents with | [j] => recur j n | _ => false
    | none => false

def Label.clear (l : Label) (tags : TagSet) := {l with tags := l.tags.filter (!tags.contains ·)}
def Agg.blending : Agg → Bool
  | .min _ | .max _ | .median _ | .percentile .. => false
  | _ => true

def releasePoint : Op → Option (Nat × String)
  | .groups j .. | .cells j .. => some (j,"suppression")
  | .shuffle j => some (j,"shuffle")
  | .pseudonymize j .. => some (j,"pseudonymize")
  | .declassify j _ reason => some (j,reason)
  | _ => none

def maskable (drop : Bool) (cols : Option (List String)) (aggs : List NamedAgg) (n : String) :=
  !drop && (cols.getD (aggs.map Prod.fst)).contains n

def suppressedField (drop : Bool) (cols : Option (List String)) (aggs : List NamedAgg)
    (coarser tags : TagSet) (d : Label) (f : Field) : Field × Label :=
  let general := coarser.contains f.name
  let masked := maskable drop cols aggs f.name
  let blend := (cols.getD (aggs.map Prod.fst)).contains f.name &&
    ((aggs.lookup f.name).map Agg.blending).getD false
  let l := if masked then f.label.join d else f.label
  let ty := if masked then ⟨f.ty.base,true⟩ else f.ty
  ({f with ty,label := if general || blend then l.clear tags else l},
    if general || blend then l else bottom)

def authorize (tags : TagSet) (eligible : Label) (t : TableTy) : Except Code TableTy :=
  if subsetNames tags eligible.tags then .ok t else .error .denied

def suppressionType (p : Program) (q : Plan) (c : Context) (tags coarser : TagSet)
    (k : Nat) (person : String) (drop : Bool) (cols : Option (List String)) : Except Code TableTy := do
  let .summarize base ns aggs := q.op | throw .invalid
  let some input := p.plans[base]?.map Plan.ty | throw .invalid
  let t := q.ty
  require (k ≥ c.minimum && !(← input.lookup person).ty.nullable && certified p p.plans.length base person)
  if let some names := cols then
    require (!names.isEmpty && subsetNames names (aggs.map Prod.fst))
    discard <| t.labels names
  for n in coarser do
    if cols.isSome || !ns.contains n || (← t.lookup n).gen == .raw || !generalized p p.plans.length base n then throw .denied
  let d := t.all.join input.all
  let changes := t.fields.map (suppressedField drop cols aggs coarser tags d)
  let eligible := changes.foldl (fun l pair => l.join pair.2) bottom
  let out := {t with fields := changes.map Prod.fst}
  if !drop then return ← authorize tags eligible out
  let out := {out with membership := t.membership.join d,order := t.order.join d}
  if (← out.labels ns).tags.any tags.contains then return ← authorize tags eligible out
  authorize tags (eligible.join out.membership) {out with membership := out.membership.clear tags}

def releaseTags (c : Context) (i : Nat) (reason : String) : Except Code TagSet := do
  let mut tags := []
  if let some (_,r,ts) := c.approvals.find? (·.1 == i) then
    if r != reason || ts.isEmpty || ts.contains "secret" then throw .denied
    tags := ts
  if !((c.coarser.lookup i).getD []).isEmpty && (tags.isEmpty || reason != "suppression") then throw .denied
  return tags

def pseudoField (n : String) (tags : TagSet) (x : Field) :=
  if x.name == n then {x with ty := ⟨.text,false⟩,label := x.label.clear tags,gen := .raw} else x

def releaseType (p : Program) (i : Nat) (op : Op) (ctx : Option Context) : Except Code TableTy := do
  let some (j,reason) := releasePoint op | throw .invalid
  let some q := (p.plans.take i)[j]? | throw .invalid
  let c := ctx.getD ⟨5,false,false,[],[],[]⟩
  let tags ← releaseTags c i reason
  let coarser := (c.coarser.lookup i).getD []
  let t := q.ty
  match op with
  | .shuffle _ => authorize tags t.order {t with order := t.order.clear tags}
  | .declassify _ n _ =>
    if reason.toList.all unicodeSpace || (ctx.isSome && (c.forbidManual || tags.isEmpty)) then throw .denied
    let f ← t.lookup n
    authorize tags f.label {t with fields := t.fields.map fun x =>
      if x.name == n then {x with label := x.label.clear tags} else x}
  | .pseudonymize _ n key version =>
    require (version > 0)
    if (ctx.isSome && !c.grants.contains (.allowSecret key)) || tags.any (· != "pii") then throw .denied
    let f ← t.lookup n
    require (!f.ty.nullable && [Base.text,.bytes,.int].contains f.ty.base)
    authorize tags f.label (retain {t with fields := t.fields.map (pseudoField n tags)} (t.names.erase n))
  | .groups _ k person mode => suppressionType p q c tags coarser k person (mode == .drop) none
  | .cells _ k person cols => suppressionType p q c tags coarser k person false (some cols)
  | _ => throw .invalid

def identityAssignment (n : String) : Expr → Bool
  | .e _ _ _ _ (.field m) => m == n
  | _ => false

def sameKey (key k : List String) := k.length == key.length && subsetNames key k

def recoveryParent (p : Program) (n : String) (key : List String) : Op → Option (Nat × String × List String)
  | .rename j pairs =>
    let old := fun x => (pairs.lookup x).getD x
    some (j,old n,key.map old)
  | .join kind a b ns =>
    if ns.contains n && kind != .semi && kind != .anti then none else
    let left := (p.plans[a]?.map (fun plan => plan.ty.names.contains n)).getD false
    some (if left then a else b,n,key)
  | .derive j xs =>
    if key.all (fun k => ((xs.lookup k).map (identityAssignment k)).getD true) then
      match xs.lookup n with
      | none => some (j,n,key)
      | some (.e _ _ _ _ (.field old)) => some (j,old,key)
      | _ => none
    else none
  | .redact j ns => if ns.contains n || key.any ns.contains then none else some (j,n,key)
  | .pseudonymize j m .. => if key.contains m then none else some (j,n,key)
  | .longer j cols name value =>
    if n == name || n == value || key.any cols.contains then none else some (j,n,key)
  | .where j .. | .select j .. | .drop j .. | .sort j .. | .limit j ..
  | .distinct j | .dedupe j .. | .shuffle j | .window j .. | .declassify j .. => some (j,n,key)
  | _ => none

def certifiedPath (p : Program) (domain : Nat) : Nat → Nat → String → List String → Option (Nat × Key)
  | 0,_,_,_ => none
  | fuel+1,i,n,key =>
    match p.plans[i]? with
    | none => none
    | some q =>
      match q.ty.fields.find? (·.name == n) with
      | none => none
      | some f =>
        if !key.isEmpty && subsetNames key q.ty.names &&
            f.grain.origins.all (·.plan == domain) && f.grain.origins.any (sameKey key ·.determinant) then
          match q.op with
          | .read j .ok =>
            if introIndex p j .ok == some domain &&
                (p.sources[j]?.map (fun s => s.keys.any (sameKey key))).getD false then
              some (domain,key)
            else none
          | .union a b =>
            if a < i && b < i then
              match certifiedPath p domain fuel a n key, certifiedPath p domain fuel b n key with
              | some left, some right => if left == right then some left else none
              | _, _ => none
            else none
          | op => match recoveryParent p n key op with
            | none => none
            | some (j,m,k) => if j < i then certifiedPath p domain fuel j m k else none
        else none

def recoverable (p : Program) (fuel i : Nat) (n : String) (key : List String) : Bool :=
  match p.plans[i]?.bind (fun q => (q.ty.fields.find? (·.name == n)).bind (·.grain.origins.head?)) with
  | none => false
  | some first => (certifiedPath p first.plan fuel i n key).isSome

def unionField (shift : Nat) (pair : Field × Field) : Except Code Field := do
  let (f,g) := pair
  require (f.ty == g.ty)
  let keepCurrent := f.grain.risk == .current && g.grain.risk == .current &&
    disjointPlans f.grain.origins g.grain.origins
  let merged := f.grain.merge (shiftOrigins shift g.grain)
  return {f with label := f.label.join g.label,grain := if keepCurrent then merged else merged.fan,gen := .raw}

def readAncestors (p : Program) (i start : Nat) : List Nat := Id.run do
  let pref := p.plans.take i
  let mut needed := if start < pref.length then [start] else []
  let mut reads : List Nat := []
  for (q,idx) in pref.zipIdx.reverse do
    if needed.contains idx then
      match q.op with
      | .read .. => reads := idx :: reads
      | _ => needed := q.op.parents ++ needed
  return reads.eraseDups

def assignedField (t : TableTy) (reads : List Nat) (i : Nat) (xs : List NamedExpr) (n : String) : Except Code Field := do
  match xs.lookup n with
  | none => t.lookup n
  | some e =>
    if identityAssignment n e then
      let old ← t.lookup n
      return {old with name := n, ty := e.ty}
    let .e _ _ _ _ term := e
    let gen := match term with
      | .bucket .. => Gen.bucketed | .round .. => .rounded | .un .coarsen _ => .coarsened | _ => .raw
    let g := if e.grain.origins.isEmpty then {e.grain with origins := tableOrigins t reads i} else e.grain
    return ⟨n,e.ty,e.label,g,gen⟩

def deriveType (t : TableTy) (reads : List Nat) (i : Nat) (xs : List NamedExpr) : Except Code TableTy := do
  let names := xs.map Prod.fst
  require (!xs.isEmpty && names.Nodup && xs.all fun x => validExpr t.fields x.2)
  let intact := t.names.filter fun n => ((xs.lookup n).map (identityAssignment n)).getD true
  let fields ← (t.names ++ names.filter (!t.names.contains ·)).mapM (assignedField t reads i xs)
  let outcome := xs.foldl (fun l x => l.join x.2.failure) t.outcome
  return retain {t with fields,outcome} intact

def priorTy (p : Program) (i j : Nat) : Except Code TableTy :=
  match (p.plans.take i)[j]? with
  | some q => .ok q.ty
  | none => .error .invalid

def inferRaw (p : Program) (i : Nat) (op : Op) (ctx : Option Context) : Except Code TableTy :=
  let prior := priorTy p i
  match op with
  | .read j arm => do
    let some s := p.sources[j]? | throw .invalid
    if arm == .ok then return s.ty.accepted
    let some b := s.ty.quarantine | throw .invalid
    return b
  | .window j ns os ws => do windowType (← prior j) (readAncestors p i j) i ns os ws
  | .wider j n v cs => do widerType (← prior j) n v cs
  | .longer j cs n v => do longerType (← prior j) (readAncestors p i j) i cs n v
  | .summarize j ns aggs => do summaryType (← prior j) (readAncestors p i j) j ns aggs
  | .join k a b ns => do joinType k (← prior a) (← prior b) ns
  | .union a b => do
    let x ← prior a
    let y ← prior b
    require (x.names == y.names)
    let fields ← (x.fields.zip y.fields).mapM (unionField (nextStream x))
    return ⟨canonicalizeFields fields,x.membership.join y.membership,x.axes.join y.axes,⟨[],false⟩,x.outcome.join y.outcome⟩
  | .where j e => do
    let t ← prior j
    require (validExpr t.fields e && e.ty == ⟨.bool,false⟩)
    let r := t.membership.join e.label
    return {t with membership := r,order := r.join t.order,outcome := t.outcome.join e.failure}
  | .select j ns | .drop j ns | .redact j ns => do
    let t ← prior j
    require (!ns.isEmpty)
    discard <| t.labels ns
    match op with
    | .select .. => return retain {t with fields := ← ns.mapM t.lookup} ns
    | .drop .. =>
      let fields := t.fields.filter fun f => !ns.contains f.name
      return retain {t with fields} (fields.map Field.name)
    | _ =>
      let fresh := tableOrigins t (readAncestors p i j) i
      let fields := t.fields.map fun f => if ns.contains f.name then
        Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,fresh⟩ .raw else f
      return retain {t with fields} (t.names.filter fun n => !ns.contains n)
  | .rename j pairs => do
    let t ← prior j
    require (!pairs.isEmpty)
    discard <| t.labels (pairs.map Prod.snd)
    let rename := fun n => ((pairs.find? (·.2 == n)).map Prod.fst).getD n
    let move := fun (o : Origin) => {o with determinant := o.determinant.map rename}
    let fields := t.fields.map fun f => {f with name := rename f.name, grain := {f.grain with origins := orderedOrigins (f.grain.origins.map move)}}
    return {t with fields,grain := {t.grain with keys := t.grain.keys.map (·.map rename)}}
  | .derive j assignments => do deriveType (← prior j) (readAncestors p i j) i assignments
  | .sort j orders => do
    let t ← prior j
    require (!orders.isEmpty)
    return {t with order := t.axes.join (← t.labels (orders.map Order.name))}
  | .limit j n => do
    let t ← prior j
    return {(t.both t.axes) with grain := {t.grain with singleton := t.grain.singleton || n ≤ 1}}
  | .distinct j | .dedupe j _ => do
    let t ← prior j
    let ns := match op with | .dedupe _ names => names | _ => t.names
    require (!ns.isEmpty)
    let fields := t.fields.map fun f =>
      if op != .distinct j && f.grain.risk == .fannedOut && recoverable p p.plans.length j f.name ns then
        {f with grain := {f.grain with risk := .current}} else f
    return {(t.both (t.axes.join (← t.labels ns))) with fields,grain := {t.grain with keys := ns::t.grain.keys}}
  | _ => releaseType p i op ctx

def inferPlan (p : Program) (i : Nat) (op : Op) (ctx : Option Context) : Except Code TableTy := do
  let t ← inferRaw p i op ctx
  require (!t.fields.isEmpty && t.names.all identifier && t.names.Nodup)
  return {t with grain := normalize t.grain}

theorem canonicalizeFields_length (fs : List Field) : (canonicalizeFields fs).length = fs.length := by
  simp [canonicalizeFields]

theorem canonicalizeFields_names (fs : List Field) :
    (canonicalizeFields fs).map Field.name = fs.map Field.name := by
  simp [canonicalizeFields,canonicalizeField,List.map_map,Function.comp_def]

theorem canonicalizeFields_types (fs : List Field) :
    (canonicalizeFields fs).map Field.ty = fs.map Field.ty := by
  simp [canonicalizeFields,canonicalizeField,List.map_map,Function.comp_def]

theorem canonicalizeFields_labels (fs : List Field) :
    (canonicalizeFields fs).map Field.label = fs.map Field.label := by
  simp [canonicalizeFields,canonicalizeField,List.map_map,Function.comp_def]

theorem canonicalizeFields_getElem (fs : List Field) (k : Nat) (hk : k < fs.length) :
    (canonicalizeFields fs)[k]'(by simpa [canonicalizeFields_length] using hk) =
      canonicalizeField (distinctStreams fs) (fs[k]'hk) := by
  simp [canonicalizeFields]

end DanaCore
