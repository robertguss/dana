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
def ColGrain.fan (g : ColGrain) := {g with risk := worst g.risk .fannedOut}
def ColGrain.merge (a b : ColGrain) : ColGrain :=
  ⟨worst a.risk b.risk,orderedOrigins (a.origins ++ b.origins)⟩
def retain (t : TableTy) (ns : List String) : TableTy :=
  let keep := fun (o : Origin) => if subsetNames o.determinant ns then o else {o with determinant := []}
  let fields := t.fields.map fun f =>
    {f with grain := {f.grain with origins := orderedOrigins (f.grain.origins.map keep)}}
  {t with fields,grain := {t.grain with keys := t.grain.keys.filter (subsetNames · ns)}}

def leftJoinField (b : TableTy) (ns : List String) (left right : Bool) (f : Field) : Field :=
  let g := if right then f.grain else f.grain.fan
  if ns.contains f.name then
    match b.lookup f.name with
    | .error _ => f
    | .ok other =>
      let merged := g.merge other.grain
      {f with label := f.label.join other.label,grain := if left then merged else merged.fan}
  else {f with grain := g}

def rightJoinField (outer left : Bool) (d : Label) (f : Field) : Field :=
  {f with grain := if left then f.grain else f.grain.fan,ty := ⟨f.ty.base,outer || f.ty.nullable⟩, label := if outer then f.label.join d else f.label}

def joinFields (kind : Kind) (a b : TableTy) (ns : List String) (d : Label) :=
  if kind == .semi || kind == .anti then a.fields else
  a.fields.map (leftJoinField b ns (a.grain.covers ns) (b.grain.covers ns)) ++
    (b.fields.filter fun f => !ns.contains f.name).map (rightJoinField kind.outer (a.grain.covers ns) d)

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
  for n in ns do require ((← a.lookup n).ty == (← b.lookup n).ty)
  let t := {(a.both d) with outcome := a.outcome.join b.outcome}
  let grain ← joinGrain kind a b ns
  return {t with fields := joinFields kind a b ns d, grain}

def summaryType (t : TableTy) (j : Nat) (ns : List String) (aggs : List NamedAgg) : Except Code TableTy := do
  require (!aggs.isEmpty)
  let d := t.axes.join (← t.labels ns)
  let axis := if ns.isEmpty then bottom else d
  let mut fields ← ns.mapM fun n => do
    let f ← t.lookup n
    return {f with label := f.label.join d}
  let mut outcome := t.outcome
  for (n,a) in aggs do
    let ty ← a.checkedType t
    let mut l := d
    let mut g := ColGrain.mk .current [⟨j,[]⟩]
    if let some e := a.arg then
      l := l.join e.label
      outcome := outcome.join e.failure
      if !e.grain.origins.isEmpty then g := e.grain
    match a with
    | .sum _ | .count => pure ()
    | _ => g := {g with risk := .nonAdditive}
    match a with
    | .min _ | .max _ => pure ()
    | _ => outcome := outcome.join l
    fields := fields ++ [⟨n,ty,l,g,.raw⟩]
  return retain ⟨fields,axis,axis,⟨[ns],ns.isEmpty⟩,outcome⟩ ns

def Win.arg : Win → Option Expr
  | .lag e | .lead e | .runningSum e | .rollingMean e _ => some e
  | _ => none

def windowType (t : TableTy) (i : Nat) (ns : List String) (orders : List Order)
    (wins : List NamedWin) : Except Code TableTy := do
  require (!orders.isEmpty && !wins.isEmpty)
  let d := (t.axes.join (← t.labels ns)).join (← t.labels (orders.map Order.name))
  let mut fields := t.fields
  let mut outcome := t.outcome
  for (n,w) in wins do
    let mut l := d
    let mut origins := [Origin.mk i []]
    if let some e := w.arg then
      require (validExpr t.fields e)
      l := l.join e.label
      outcome := outcome.join e.failure
      if !e.grain.origins.isEmpty then origins := e.grain.origins
    let ty ← match w with
      | .lag e | .lead e => pure (ScalarTy.mk e.ty.base true)
      | .rowNumber | .rank => pure ⟨.int,false⟩
      | .runningSum e => (Agg.sum e).checkedType t
      | .rollingMean e n => do
        require (n > 0)
        (Agg.mean e).checkedType t
    if ty.base == .int && !ty.nullable then outcome := outcome.join l
    match w with
    | .runningSum _ | .rollingMean .. => outcome := outcome.join l
    | _ => pure ()
    fields := fields ++ [⟨n,ty,l,⟨.nonAdditive,origins⟩,.raw⟩]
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

def longerType (t : TableTy) (cols : List String) (n v : String) : Except Code TableTy := do
  let some c := cols.head? | throw .invalid
  let first ← t.lookup c
  let mut g := {first.grain with risk := Risk.nonAdditive}
  for col in cols do
    let f ← t.lookup col
    require (f.ty == first.ty)
    g := g.merge f.grain
  let kept := (t.fields.filter (fun f => !cols.contains f.name)).map fun f => {f with grain := f.grain.fan}
  let fields := kept ++ [⟨n,⟨.text,false⟩,bottom,⟨.current,[]⟩,.raw⟩,⟨v,first.ty,← t.labels cols,g,.raw⟩]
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
    | some (.rename j pairs) => recur j (((pairs.find? (·.1 == n)).map Prod.snd).getD n)
    | some (.derive j xs) => match xs.lookup n with
      | none => recur j n
      | some (.e _ _ _ _ (.field old)) => recur j old
      | _ => false
    | some (.where j _) | some (.select j _) | some (.drop j _) | some (.sort j _)
    | some (.limit j _) | some (.distinct j) | some (.dedupe j _) | some (.shuffle j)
    | some (.window j ..) | some (.declassify j ..) => recur j n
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

def generalized (p : Program) : Nat → Nat → String → Bool
  | 0,_,_ => false
  | fuel+1,i,n =>
    let recur := generalized p fuel
    match p.plans[i]?.map Plan.op with
    | some (.derive j xs) => match xs.lookup n with
      | none => recur j n
      | some (.e _ _ _ _ (.field old)) => old == n && recur j n
      | some (.e _ _ _ _ (.bucket _ w)) => w > 1
      | some (.e _ _ _ _ (.round _ scale)) => scale < 18
      | some (.e _ _ _ _ (.un .coarsen _)) => true
      | _ => false
    | some (.rename j pairs) => recur j ((pairs.lookup n).getD n)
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

def releaseType (p : Program) (i : Nat) (op : Op) (ctx : Option Context) : Except Code TableTy := do
  let some (j,reason) := releasePoint op | throw .invalid
  let some q := (p.plans.take i)[j]? | throw .invalid
  let c := ctx.getD ⟨5,false,false,[],[],[]⟩
  let mut tags := []
  if let some (_,r,ts) := c.approvals.find? (·.1 == i) then
    if r != reason || ts.isEmpty || ts.contains "secret" then throw .denied
    tags := ts
  let coarser := (c.coarser.lookup i).getD []
  if !coarser.isEmpty && (tags.isEmpty || reason != "suppression") then throw .denied
  let mut eligible := bottom
  let mut t := q.ty
  match op with
  | .shuffle _ =>
    eligible := t.order
    t := {t with order := t.order.clear tags}
  | .declassify _ n _ =>
    if reason.trimAscii.isEmpty || (ctx.isSome && (c.forbidManual || tags.isEmpty)) then throw .denied
    eligible := (← t.lookup n).label
    t := {t with fields := t.fields.map fun f => if f.name == n then {f with label := f.label.clear tags} else f}
  | .pseudonymize _ n key version =>
    require (version > 0)
    if (ctx.isSome && !c.grants.contains (.allowSecret key)) || tags.any (· != "pii") then throw .denied
    let f ← t.lookup n
    require (!f.ty.nullable && [Base.text,.bytes,.int].contains f.ty.base)
    eligible := f.label
    let fields := t.fields.map fun x => if x.name == n then
      {x with ty := ⟨.text,false⟩,label := x.label.clear tags,gen := .raw} else x
    t := retain {t with fields} (t.names.erase n)
  | .groups _ k person _ | .cells _ k person _ =>
    let .summarize base ns aggs := q.op | throw .invalid
    let some input := p.plans[base]?.map Plan.ty | throw .invalid
    require (k ≥ c.minimum && !(← input.lookup person).ty.nullable && certified p p.plans.length base person)
    let d := t.all.join input.all
    let drop := op == .groups j k person .drop
    let mut selected := aggs.map Prod.fst
    if let .cells _ _ _ cols := op then
      require (!cols.isEmpty && subsetNames cols selected)
      discard <| t.labels cols
      selected := cols
    for n in coarser do
      if !ns.contains n || (← t.lookup n).gen == .raw || !generalized p p.plans.length base n then throw .denied
    let mut fields := []
    for f in t.fields do
      let mut x := f
      if coarser.contains f.name then
        eligible := eligible.join f.label
        x := {f with label := f.label.clear tags}
      if selected.contains f.name then
        if !drop then x := {f with ty := ⟨f.ty.base,true⟩,label := f.label.join d}
        if ((aggs.lookup f.name).map Agg.blending).getD false then
          eligible := eligible.join x.label
          x := {x with label := x.label.clear tags}
      fields := fields ++ [x]
    t := {t with fields}
    if drop then
      t := {t with membership := t.membership.join d,order := t.order.join d}
      if !(← t.labels ns).tags.any tags.contains then
        eligible := eligible.join t.membership
        t := {t with membership := t.membership.clear tags}
  | _ => throw .invalid
  unless subsetNames tags eligible.tags do throw .denied
  return t

def recoverable (p : Program) : Nat → Nat → String → List String → Bool
  | 0,_,_,_ => false
  | fuel+1,i,n,key => Id.run do
    let some q := p.plans[i]? | return false
    let some f := q.ty.fields.find? (·.name == n) | return false
    let some first := f.grain.origins.head? | return false
    let same := fun k => k.length == key.length && subsetNames key k
    unless f.grain.origins.all (·.plan == first.plan) && f.grain.origins.any (same ·.determinant) do return false
    let recur := recoverable p fuel
    match q.op with
    | .read j .ok => return (p.sources[j]?.map (fun s => s.keys.any same)).getD false
    | .rename j pairs =>
      let old := fun x => ((pairs.find? (·.1 == x)).map Prod.snd).getD x
      return recur j (old n) (key.map old)
    | .join kind a b ns =>
      if ns.contains n && kind != .semi && kind != .anti then return false
      let left := (p.plans[a]?.map (fun plan => plan.ty.names.contains n)).getD false
      return recur (if left then a else b) n key
    | .derive j xs => return match xs.lookup n with
      | none => recur j n key
      | some (.e _ _ _ _ (.field old)) => recur j old key
      | _ => false
    | .where j .. | .select j .. | .drop j .. | .sort j .. | .limit j .. | .distinct j
    | .dedupe j .. | .shuffle j | .redact j .. | .window j .. | .declassify j ..
    | .pseudonymize j .. | .longer j .. => return recur j n key
    | _ => return false

def inferPlan (p : Program) (i : Nat) (op : Op) (ctx : Option Context) : Except Code TableTy := do
  let prior := fun j => match (p.plans.take i)[j]? with
    | some q => Except.ok q.ty | none => Except.error Code.invalid
  let t ← (match op with
    | .read j arm => do
      let some s := p.sources[j]? | throw .invalid
      if arm == .ok then return s.ty.accepted
      let some b := s.ty.quarantine | throw .invalid
      return b
    | .window j ns os ws => do windowType (← prior j) i ns os ws
    | .wider j n v cs => do widerType (← prior j) n v cs
    | .longer j cs n v => do longerType (← prior j) cs n v
    | .summarize j ns aggs => do summaryType (← prior j) j ns aggs
    | .join k a b ns => do joinType k (← prior a) (← prior b) ns
    | .union a b => do
      let x ← prior a
      let y ← prior b
      require (x.names == y.names)
      let fields ← (x.fields.zip y.fields).mapM fun (f,g) => do
        require (f.ty == g.ty)
        return {f with label := f.label.join g.label,grain := (f.grain.merge g.grain).fan,gen := .raw}
      return ⟨fields,x.membership.join y.membership,x.axes.join y.axes,⟨[],false⟩,x.outcome.join y.outcome⟩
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
        let fields := t.fields.map fun f => if ns.contains f.name then
          Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,[⟨i,[]⟩]⟩ .raw else f
        return retain {t with fields} (t.names.filter fun n => !ns.contains n)
    | .rename j pairs => do
      let t ← prior j
      require (!pairs.isEmpty)
      discard <| t.labels (pairs.map Prod.snd)
      let rename := fun n => ((pairs.find? (·.2 == n)).map Prod.fst).getD n
      let move := fun (o : Origin) => {o with determinant := o.determinant.map rename}
      let fields := t.fields.map fun f => {f with name := rename f.name, grain := {f.grain with origins := orderedOrigins (f.grain.origins.map move)}}
      return {t with fields,grain := {t.grain with keys := t.grain.keys.map (·.map rename)}}
    | .derive j assignments => do
      let t ← prior j
      require (!assignments.isEmpty && (assignments.map Prod.fst).Nodup)
      let mut intact := t.names
      let mut fields := t.fields
      let mut outcome := t.outcome
      for (n,e) in assignments do
        require (validExpr t.fields e)
        outcome := outcome.join e.failure
        let .e _ _ _ _ term := e
        if term == .field n then continue
        intact := intact.erase n
        let gen := match term with
          | .bucket .. => Gen.bucketed | .round .. => .rounded | .un .coarsen _ => .coarsened | _ => .raw
        let g := if e.grain.origins.isEmpty then {e.grain with origins := [⟨i,[]⟩]} else e.grain
        let f := Field.mk n e.ty e.label g gen
        fields := if t.names.contains n then fields.map (fun old => if old.name == n then f else old) else fields ++ [f]
      return retain {t with fields,outcome} intact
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
    | _ => releaseType p i op ctx)
  require (!t.fields.isEmpty && t.names.all identifier && t.names.Nodup)
  return {t with grain := normalize t.grain}

end DanaCore
