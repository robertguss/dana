import DanaCore.PlanType
namespace DanaCore

def declaredFields (p : Program) (i : Nat) (s : Source) :=
  let keys := s.ty.accepted.grain.keys
  let origins := (introIndex p i .ok).toList.flatMap fun j => (if keys.isEmpty then [[]] else keys).map (Origin.mk j 0)
  s.columns.map fun col => Field.mk col.name col.ty col.label ⟨col.risk,origins⟩ .raw

def declaredQuarantine (p : Program) (i : Nat) (s : Source) : Option TableTy :=
  match s.ty.adapter with
  | .db .. => none
  | _ =>
    let t := s.ty.accepted
    let q := ["line","column","error_kind"].map fun n =>
      Field.mk n ⟨if n == "line" then .int else .text,false⟩ t.all
        ⟨.current,(introIndex p i .bad).toList.map (fun j => ⟨j,0,["line"]⟩)⟩ .raw
    some ⟨q,t.membership,t.order,⟨[["line"]],false⟩,t.outcome⟩

def admissionOutcome (s : Source) := s.ty.accepted.all

def checkSource (p : Program) (i : Nat) (s : Source) (ctx : Option Context) : Except Code Unit :=
  if s.ty.accepted.fields != declaredFields p i s || s.ty.quarantine != declaredQuarantine p i s ||
      s.ty.accepted.grain != normalize ⟨s.keys,false⟩ then .error .invalid
  else do
    let t := s.ty.accepted
    require (identifier s.name && !s.columns.isEmpty && (s.columns.map Column.name).Nodup && (s.columns.map Column.raw).Nodup)
    let db := match s.ty.adapter with | .db .. => true | _ => false
    let a := t.all
    let outcome := admissionOutcome s
    require (t.outcome == outcome)
    for k in s.keys do
      require (!k.isEmpty)
      discard <| t.labels k
      for n in k do require (!(← t.lookup n).ty.nullable)
    if db then require (t.order.join (← t.labels (s.keys.headD t.names)) == t.order)
    for col in s.columns do
      require (identifier col.name && (db || (col.label.join t.membership == t.membership &&
        col.label.join t.order == t.order)) && col.risk != .fannedOut && (!col.person || !col.ty.nullable))
      if let some e := col.predicate then require (validExpr t.fields e && e.ty == ⟨.bool,false⟩)
    if let some c := ctx then
      let target := match s.ty.adapter with
        | .db d n => Target.db d n
        | .file path _ => Target.file path
      unless c.grants.any (fun | .allowRead x ts => target == x && a.within ts | _ => false) do throw .denied
    require (a.within p.tags)

def asciiLower (s : String) : String :=
  s.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def delimited (path : String) : Bool :=
  let lower := asciiLower path
  [".csv",".tsv"].any fun ext => ["",".gz",".zst"].any fun suffix => lower.endsWith (ext ++ suffix)

def reachable (p : Program) (t : Test) : List Nat := Id.run do
  let mut needed := t.assertions.filterMap fun | .equal j _ => some j | _ => none
  for (q,i) in p.plans.zipIdx.reverse do
    if needed.contains i then needed := q.op.parents ++ needed
  return needed.eraseDups

def testLabels (p : Program) (t : Test) : List Label :=
  let needed := reachable p t
  let sinks := p.sinks.filterMap fun s => if needed.contains s.plan then some s.ty.input.all else none
  sinks ++ t.assertions.flatMap fun
    | .assert e => [e.label,e.failure]
    | .equal j _ => (p.plans[j]?.map fun q => q.ty.all).toList

def jobOutcome (p : Program) : Label :=
  let sinks := p.sinks.filterMap fun s => match s.ty.destination with
    | .dbUpsert .. => some s.ty.input.all
    | _ => none
  let labels := p.sources.map (fun s => s.ty.accepted.outcome) ++
    p.plans.map (fun q => q.ty.outcome) ++ sinks ++ p.tests.flatMap (testLabels p)
  labels.foldl Label.join bottom

def interpretsCells (s : Sink) : Bool :=
  match s.ty.destination with
  | .file path _ false => delimited path && s.ty.input.fields.any (fun f => f.ty.base == .text)
  | _ => false

def labelTrusted (x : Except Code Label) : Bool :=
  match x with | .ok l => l.trust == .trusted | .error _ => false

def sourceControlTrusted (s : Source) : Bool :=
  let t := s.ty.accepted
  match s.ty.adapter with
  | .db .. =>
    t.axes.trust == .trusted &&
    s.keys.all (fun k => labelTrusted (t.labels k)) &&
    s.columns.all fun c => match c.predicate with
      | none => true
      | some e => e.label.trust == .trusted && e.failure.trust == .trusted
  | _ => t.axes.trust == .trusted

def planControlTrusted (p : Program) (q : Plan) : Bool :=
  let exprOk := fun (t : TableTy) (e : Expr) =>
    let (c,tr) := exprUnvalidatedFail e
    !c || (t.axes.trust == .trusted && tr == .trusted)
  match q.op with
  | .where j e => (p.plans[j]?.map fun prev => exprOk prev.ty e).getD false
  | .derive j xs => (p.plans[j]?.map fun prev => xs.all fun x => exprOk prev.ty x.2).getD false
  | .summarize j ns aggs =>
    (p.plans[j]?.map fun prev => aggs.all fun (_,a) => match a with
      | .min e | .max e => exprOk prev.ty e
      | _ => prev.ty.axes.trust == .trusted && labelTrusted (prev.ty.labels ns) &&
          a.arg.all (fun e => e.label.trust == .trusted && (exprUnvalidatedFail e).2 == .trusted)).getD false
  | .window j ns os ws =>
    (p.plans[j]?.map fun prev => ws.all fun (_,w) => match w with
      | .lag e | .lead e => exprOk prev.ty e
      | _ => prev.ty.axes.trust == .trusted && labelTrusted (prev.ty.labels ns) &&
          labelTrusted (prev.ty.labels (os.map Order.name)) &&
          w.arg.all (fun e => e.label.trust == .trusted && (exprUnvalidatedFail e).2 == .trusted)).getD false
  | .wider j n v _ =>
    (p.plans[j]?.map fun prev =>
      let kept := prev.ty.names.filter (fun x => x != n && x != v)
      prev.ty.axes.trust == .trusted && labelTrusted (prev.ty.labels kept) &&
      match prev.ty.lookup n with | .ok f => f.label.trust == .trusted | .error _ => false).getD false
  | .shuffle j => (p.plans[j]?.map fun prev => prev.ty.axes.trust == .trusted).getD false
  | .pseudonymize j n _ _ =>
    (p.plans[j]?.map fun prev => prev.ty.axes.trust == .trusted &&
      match prev.ty.lookup n with | .ok f => f.label.trust == .trusted | .error _ => false).getD false
  | _ => true

def sinkControlTrusted (s : Sink) : Bool :=
  match s.ty.destination with
  | .dbUpsert _ _ keys => s.ty.input.axes.trust == .trusted && labelTrusted (s.ty.input.labels keys)
  | _ => true

def controlTrusted (p : Program) : Bool :=
  p.sources.all sourceControlTrusted && p.plans.all (planControlTrusted p) && p.sinks.all sinkControlTrusted

def planAncestors (p : Program) (plan : Nat) : List Nat := Id.run do
  let mut needed := if plan < p.plans.length then [plan] else []
  for (q,i) in p.plans.zipIdx.reverse do
    if needed.contains i then needed := q.op.parents ++ needed
  return needed.eraseDups

def sinkClearedTags (p : Program) (ctx : Option Context) (plan : Nat) : TagSet :=
  match ctx with
  | none => []
  | some c =>
    let anc := planAncestors p plan
    let approved := c.approvals.filter fun (idx,reason,_) =>
      anc.contains idx &&
      match p.plans[idx]?.bind fun q => releasePoint q.op with
      | some (_,expected) => expected == reason
      | none => false
    ((approved.flatMap fun (_,_,ts) => ts).filter (· != "secret")).eraseDups.mergeSort

def sinkResidualOutcome (p : Program) (ctx : Option Context) (plan : Nat) : Label :=
  (jobOutcome p).clear (sinkClearedTags p ctx plan)

def verifySink (p : Program) (s : Sink) (ctx : Option Context) : Except Code Unit := do
  let t := s.ty.input
  require (identifier s.name && p.plans[s.plan]?.map Plan.ty == some t && subsetNames s.ty.allows p.tags)
  let jobOut := jobOutcome p
  let resOut := sinkResidualOutcome p ctx s.plan
  let l := t.all.join resOut
  if s.ty.destination == .stdout then
    require s.ty.allows.isEmpty
    if let some c := ctx then
      if (!l.tags.isEmpty || !c.approvals.isEmpty || !jobOut.tags.isEmpty) && !c.exportEnabled then
        throw .denied
    return ()
  let (target,protectedDest) ← (match s.ty.destination with
    | .stdout => throw .invalid
    | .file path priv sanitize => do
      require (!(path.splitOn "/").any (fun n => ["",".",".."].contains n) && (!sanitize || delimited path))
      if delimited path && !sanitize && t.fields.any (fun f => f.ty.base == .text && (f.label.trust == .untrusted || t.axes.trust == .untrusted)) then
        throw .denied
      pure (Target.file path,priv)
    | .dbUpsert db table keys => do
      require (!keys.isEmpty)
      discard <| t.labels keys
      for n in keys do require (!(← t.lookup n).ty.nullable)
      require (t.grain.covers keys)
      pure (Target.db db table,true))
  if !l.within s.ty.allows || (!l.tags.isEmpty && !protectedDest) then throw .denied
  if let some c := ctx then
    unless c.grants.any (fun | .allowWrite x ts => x == target && l.within ts | _ => false) do throw .denied
    if !l.tags.isEmpty || !c.approvals.isEmpty || !jobOut.tags.isEmpty then
      unless c.exportEnabled && (l.tags.isEmpty || protectedDest) &&
        c.grants.any (fun | .allowExport x ts => x == target && l.within ts | _ => false) do throw .denied

def checkSink (p : Program) (s : Sink) (ctx : Option Context) : Except Code Unit :=
  match verifySink p s ctx with
  | .error e => .error e
  | .ok () => if interpretsCells s && !controlTrusted p then .error .denied else .ok ()

def validTable (t : TableTy) (rows : List (List Expr)) : Bool :=
  rows.all fun r => r.length == t.fields.length && (r.zip t.fields).all fun (e,f) =>
    validExpr [] e && e.ty.base == f.ty.base && (!e.ty.nullable || f.ty.nullable)

def checkTest (p : Program) (t : Test) : Except Code Unit := do
  require (!t.assertions.isEmpty)
  for a in t.assertions do
    match a with
    | .assert e => require (e.ty == ⟨.bool,false⟩ && validExpr [] e)
    | .equal j rows =>
      let some q := p.plans[j]? | throw .invalid
      require (validTable q.ty rows)
  let mut sources := []
  let mut secrets := []
  for i in reachable p t do
    let some q := p.plans[i]? | throw .invalid
    match q.op with
    | .read j _ => sources := sources.insert j
    | .pseudonymize _ _ key _ => secrets := secrets.insert key
    | _ => pure ()
  for fake in t.fakes do
    match fake with
    | .secret key _ =>
      require (secrets.contains key)
      secrets := secrets.erase key
    | .rows j rows =>
      require (sources.contains j)
      sources := sources.erase j
      let some s := p.sources[j]? | throw .invalid
      require (validTable s.ty.accepted rows)
  require (sources.isEmpty && secrets.isEmpty)

def numberVisit (p : Program) : Nat → Nat → Nat → Except Code Nat
  | 0,_,_ => .error .invalid
  | fuel+1,next,i => do
    if i < next then return next
    let some q := p.plans[i]? | throw .invalid
    let n ← q.op.parents.foldlM (numberVisit p fuel) next
    require (n == i)
    return n+1

def numbering (p : Program) : Except Code Unit := do
  let roots := p.sinks.map Sink.plan ++ p.tests.flatMap (fun t =>
    t.assertions.filterMap fun | .equal j _ => some j | _ => none)
  discard <| roots.foldlM (numberVisit p (p.plans.length+1)) 0
  let reads := p.plans.filterMap fun q => match q.op with | .read j a => some (j,a) | _ => none
  require reads.Nodup

def checkEach (f : α → Except Code Unit) : List α → Except Code Unit
  | [] => .ok ()
  | a::xs => match f a with
    | .error e => .error e
    | .ok () => checkEach f xs

def sourceTarget (s : Source) : Target :=
  match s.ty.adapter with
  | .db d n => .db d n
  | .file path _ => .file path

def checkHeader (p : Program) (ctx : Option Context) : Except Code Unit := do
  require (["ferpa","financial","health","pii","secret"].all p.tags.contains &&
    p.tags.all (fun n => identifier n && n != "untrusted") &&
    (p.sources.map Source.name).Nodup && (p.sources.map sourceTarget).Nodup && (p.sinks.map Sink.name).Nodup)
  if let some c := ctx then
    require ((c.grants.map grantIdentity).Nodup && c.minimum ≥ 5 && (c.approvals.map Prod.fst).Nodup && (c.coarser.map Prod.fst).Nodup)
    require (c.approvals.all fun a => (p.plans[a.1]?.bind fun q => releasePoint q.op).isSome)
    require (c.coarser.all fun d => c.approvals.any (·.1 == d.1))
  numbering p

def checkPlan (p : Program) (ctx : Option Context) (entry : Plan × Nat) : Except Code Unit :=
  match inferPlan p entry.2 entry.1.op ctx with
  | .error e => .error e
  | .ok ty => require (entry.1.ty == ty)

def checkGraph (p : Program) (ctx : Option Context) : Except Code Unit :=
  match checkHeader p ctx with
  | .error e => .error e
  | .ok () =>
    match checkEach (fun pair => checkSource p pair.2 pair.1 ctx) p.sources.zipIdx with
    | .error e => .error e
    | .ok () => checkEach (checkPlan p ctx) p.plans.zipIdx

def checkTests (p : Program) : Except Code Unit := do
  require (p.tests.map Test.title).Nodup
  for t in p.tests do checkTest p t

def check (p : Program) (ctx : Option Context) : Except Code Unit :=
  match checkGraph p ctx with
  | .error e => .error e
  | .ok () =>
    match checkEach (fun s => checkSink p s ctx) p.sinks with
    | .error e => .error e
    | .ok () => checkTests p

end DanaCore
