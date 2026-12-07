import DanaCore.Relations
import DanaCore.Check
import DanaCore.Pagination

namespace DanaCore


def textValue (s : String) : Value := ⟨⟨.text,false⟩,.text s⟩

abbrev Rejection := String × Code

def constraintFailure (row : List (String × Value)) : List Column → Except Code (Option Rejection)
  | [] => .ok none
  | c::cs => do
    if let some e := c.predicate then
      if (← evalExpr row e).payload != .bool true then return some (c.name,.constraint)
    constraintFailure row cs

def classify (s : Source) : Record → Except Code (Sum Rejection (List Value))
  | .invalid n k =>
    if !n.isEmpty && !s.ty.accepted.names.contains n then .error .invalid
    else if k == "shape" then .ok (.inl (n,.shape))
    else if k == "decode" then .ok (.inl (n,.decode)) else .error .invalid
  | .row vs =>
    if vs.length != s.columns.length then .ok (.inl ("",.shape))
    else match (s.columns.zip vs).find? (fun (c,v) => c.ty != v.ty || !decide (conforms c.ty v.payload)) with
    | some (c,_) => .ok (.inl (c.name,.decode))
    | none =>
      match constraintFailure (s.ty.accepted.names.zip vs) s.columns with
      | .error e => .error e
      | .ok (some err) => .ok (.inl err)
      | .ok none => .ok (.inr vs)

def orderedRows (s : Source) (db : Bool) (good : Rows) :=
  let names := s.ty.accepted.names
  let order := (s.keys.headD names).map Order.asc
  if db then good.reverse.mergeSort (fun a b => rowOrder names a b order != .gt) else good.reverse

def insertRow (s : Source) (db : Bool) (i : Nat) (good bad : Rows) (r : Record) :
    Except Code (Rows × Rows) :=
    match classify s r with
    | .error e => .error e
    | .ok (.inl (n,k)) =>
      if db then .error k else
      match intResult i with
      | .error e => .error e
      | .ok line =>
        let row := [⟨⟨.int,false⟩,line⟩,textValue n,textValue (put k).render]
        .ok (good,row::bad)
    | .ok (.inr vs) =>
      if s.keys.any (fun key => good.any (fun row =>
          project s.ty.accepted.names key row == project s.ty.accepted.names key vs)) then .error .duplicate
      else .ok (vs::good,bad)

def collectRows (s : Source) (db : Bool) : Nat → Rows → Rows → List Record → Except Code (Rows × Rows)
  | _,good,bad,[] => .ok (orderedRows s db good,bad.reverse)
  | i,good,bad,r::rs =>
    match insertRow s db i good bad r with
    | .error e => .error e
    | .ok (xs,ys) => collectRows s db (i+1) xs ys rs

def admitRows (s : Source) (records : List Record) : Except Code (Rows × Rows) :=
  collectRows s (match s.ty.adapter with | .db .. => true | _ => false) 1 [] [] records

def sourceRows (ctx : Context) (i : Nat) (s : Source) (input : Input) :
    Option (List RequestEvent × Except Code (Rows × Rows)) :=
  match s.ty.adapter,input with
  | .https h path _ mode _,.pagesInput j pages =>
    if i != j then none else
    match httpsKeys ctx s.ty.adapter s.ty.accepted.outcome with
    | .error _ => none
    | .ok keys =>
      let (trace,status) := paginate i h path mode keys (pages.map Page.metadata)
      some (trace,status.bind (fun _ => admitRows s (pages.flatMap Page.records)))
  | .db ..,.rowsInput j rows | .file _,.rowsInput j rows =>
    if i != j then none else some ([],admitRows s rows)
  | _,_ => none

def hazardous (s : String) : Bool :=
  let spaceOrControl := fun c => unicodeSpace c || !(cleanToken (String.singleton c))
  let prefixControl := ['\t','\r','\n']
  let beforeControl := s.dropWhile (fun c => !prefixControl.contains c && spaceOrControl c)
  let stripped := s.dropWhile spaceOrControl
  prefixControl.contains beforeControl.toString.front || ['=','+','-','@'].contains stripped.toString.front

def sanitizeText (trust : Trust) (s : String) : String :=
  if trust == .untrusted || hazardous s then "'" ++ s else s

def serializeCell (pair : Field × Value) : Value :=
  match pair.2.payload with
  | .text x => {pair.2 with payload := .text (sanitizeText pair.1.label.trust x)}
  | _ => pair.2

def makeIntent (i : Nat) (s : Sink) (rows : Rows) : Except Code Intent := do
  let t := s.ty.input
  match s.ty.destination with
  | .dbUpsert _ _ keys =>
    unless (rows.map (project t.names keys)).Nodup do throw .duplicate
    return ⟨i,rows⟩
  | .file _ _ true =>
    return ⟨i,rows.map fun r => (t.fields.zip r).map serializeCell⟩
  | _ => return ⟨i,rows⟩

def fixtureTable (t : TableTy) (rows : List (List Expr)) : Except Code Rows :=
  rows.mapM fun r => (r.zip t.fields).mapM fun (e,f) => do return ⟨f.ty,(← evalExpr [] e).payload⟩

def fixtureInput (i : Nat) (s : Source) (fake : Fake) (input : Input) : Except Code Unit := do
  match fake,input with
  | .rows _ rows,.rowsInput j records =>
    require (i == j)
    require ((← fixtureTable s.ty.accepted rows).map Record.row == records)
  | .pages _ raw,.pagesInput j pages =>
    require (i == j && raw.length == pages.length)
  | _,_ => throw .invalid

abbrev TestInputs := List RequestEvent × Label × Except Code (List (Rows × Rows))

def testSources (ctx : Context) (t : Test) : Nat → List Source → List Input → Label → TestInputs
  | _,[],xs,l => ([],l,if xs.isEmpty then .ok [] else .error .invalid)
  | i,s::ss,xs,l =>
    match t.fakes.find? (fun | .rows j _ | .pages j _ => j == i | _ => false) with
    | none =>
      let rest := testSources ctx t (i+1) ss xs l
      (rest.1,rest.2.1,rest.2.2.map (([],[]) :: ·))
    | some fake =>
      let next := l.join s.ty.accepted.outcome
      match xs with
      | [] => ([],next,.error .invalid)
      | x::tail =>
        match fixtureInput i s fake x with
        | .error e => ([],next,.error e)
        | .ok () =>
          match sourceRows ctx i s x with
          | none => ([],next,.error .invalid)
          | some (trace,.error e) => (trace,next,.error e)
          | some (trace,.ok rows) =>
            let rest := testSources ctx t (i+1) ss tail next
            (trace ++ rest.1,rest.2.1,rest.2.2.map (rows :: ·))

structure PrefixResult where
  bags : Array Rows
  status : Except (Code × Label) Label

def testStep (p : Program) (env : Environment) (inputs : Array (Rows × Rows))
    (bags : Array Rows) (q : Plan) : Except Code Rows :=
  match q.op with
  | .shuffle j => match bags[j]? with | some rows => .ok rows | none => .error .invalid
  | _ => evalPlan p bags.size q inputs bags env.permutations env.macs

def testPrefix (p : Program) (env : Environment) (inputs : Array (Rows × Rows)) (needed : List Nat) :
    List Plan → Array Rows → Label → PrefixResult
  | [],bags,l => ⟨bags,.ok l⟩
  | q::qs,bags,l =>
    if !needed.contains bags.size then testPrefix p env inputs needed qs (bags.push []) l else
    let next := l.join q.ty.outcome
    match testStep p env inputs bags q with
    | .error e => ⟨bags,.error (e,next)⟩
    | .ok rows => testPrefix p env inputs needed qs (bags.push rows) next

def testPlans (p : Program) (t : Test) (env : Environment) (prior : Label)
    (inputs : Array (Rows × Rows)) : Label × Except Code Unit := Id.run do
  let needed := reachable p t
  if env.permutations.any (fun (_,n,xs) => xs != List.range n) then return (prior,.error .invalid)
  let run := testPrefix p env inputs needed p.plans #[] prior
  let mut outcome := prior
  match run.status with
  | .error (e,d) => return (d,.error e)
  | .ok d => outcome := d
  let bags := run.bags
  for (s,i) in p.sinks.zipIdx do
    if needed.contains s.plan then
      outcome := outcome.join s.ty.input.all
      let some rows := bags[s.plan]? | return (outcome,.error .invalid)
      if let .error e := makeIntent i s rows then return (outcome,.error e)
  for a in t.assertions do
    match a with
    | .assert e =>
      outcome := (outcome.join e.failure).join e.label
      match evalExpr [] e with
      | .ok ⟨_,.bool true⟩ => pure ()
      | .ok _ => return (outcome,.error .assertion)
      | .error code => return (outcome,.error code)
    | .equal j expected =>
      let some q := p.plans[j]? | return (outcome,.error .invalid)
      outcome := outcome.join q.ty.all
      match fixtureTable q.ty expected with
      | .error code => return (outcome,.error code)
      | .ok rows => if bags[j]? != some rows then return (outcome,.error .assertion)
  return (outcome,.ok ())

def testRun (p : Program) (ctx : Context) (t : Test) (env : Environment)
    (prior : Label) : List RequestEvent × Label × Except Code Unit :=
  let prepared := testSources ctx t 0 p.sources env.inputs prior
  (prepared.1,match prepared.2.2 with
    | .error e => (prepared.2.1,.error e)
    | .ok inputs => testPlans p t env prepared.2.1 inputs.toArray)

abbrev SourceResult := List RequestEvent × Except Code (Rows × Rows)
abbrev TestResult := List RequestEvent × Label × Except Code Unit

def prepareFrom (ctx : Context) : Nat → List Source → List Input → Option (List SourceResult)
  | _,[],[] => some []
  | i,s::ss,x::xs => do return (← sourceRows ctx i s x) :: (← prepareFrom ctx (i+1) ss xs)
  | _,_,_ => none

def prepareSources (p : Program) (ctx : Context) (env : Environment) : Option (List SourceResult) :=
  prepareFrom ctx 0 p.sources env.inputs

def stage (bags : Array Rows) : Nat → List Sink → Label → Except (Code × Label) (List Intent × Label)
  | _,[],l => .ok ([],l)
  | i,s::ss,l =>
    match bags[s.plan]? with
    | none => .error (.invalid,bottom)
    | some rows =>
      let next := match s.ty.destination with | .dbUpsert .. => l.join s.ty.input.all | _ => l
      match makeIntent i s rows with
      | .error e => .error (e,next)
      | .ok x =>
        match stage bags (i+1) ss next with
        | .error e => .error e
        | .ok (xs,outcome) => .ok (x::xs,outcome)

def runPlans (r : Request) (inputs : Array (Rows × Rows)) :
    List Plan → Array Rows → Label → PrefixResult
  | [],bags,l => ⟨bags,.ok l⟩
  | q::qs,bags,l =>
    let next := l.join q.ty.outcome
    match evalPlan r.program bags.size q inputs bags r.live.permutations r.live.macs with
    | .error e => ⟨bags,.error (e,next)⟩
    | .ok rows => runPlans r inputs qs (bags.push rows) next

def gather : List Source → List SourceResult → Label →
    Except (Code × Label) (List (Rows × Rows) × Label)
  | [],[],l => .ok ([],l)
  | s::ss,(_,status)::xs,l => do
    let next := l.join s.ty.accepted.outcome
    match status with
    | .error e => throw (e,next)
    | .ok rows =>
      let (rest,outcome) ← gather ss xs next
      return (rows::rest,outcome)
  | _,_,_ => .error (.invalid,bottom)

def evaluatedPrefix (r : Request) (sources : List SourceResult) : PrefixResult :=
  match gather r.program.sources sources bottom with
  | .error e => ⟨#[],.error e⟩
  | .ok (inputs,outcome) => runPlans r inputs.toArray r.program.plans #[] outcome

def materialize (r : Request) (sources : List SourceResult) :
    Except (Code × Label) (Array Rows × Label) :=
  let evaluated := evaluatedPrefix r sources
  evaluated.status.map (evaluated.bags,·)

def testStatus : Label → List TestResult → Option (Code × Label)
  | _,[] => none
  | l,(_,d,.error e)::_ => some (e,l.join d)
  | l,(_,d,.ok ())::xs => testStatus (l.join d) xs

def finish (r : Request) (sources : List SourceResult) (tests : List TestResult)
    (events : List RequestEvent) : Result :=
  match materialize r sources with
  | .error (e,l) => .error e l
  | .ok (bags,l) =>
    match stage bags 0 r.program.sinks l with
    | .error (e,d) => .error e d
    | .ok (intents,d) =>
      match testStatus d tests with
      | some (e,label) => .error e label
      | none => .ok (bags.toList.zipIdx.map Prod.swap) events intents (r.program.tests.map fun _ => true)

structure Execution where
  targets : List Destination
  requests : List RequestEvent
  result : Result

def execute (r : Request) : Execution :=
  match check r.program (some r.context) with
  | .error e => ⟨[],[],.error e bottom⟩
  | .ok () =>
    if r.tests.length != r.program.tests.length then ⟨[],[],.error .invalid bottom⟩ else
    match prepareSources r.program r.context r.live with
    | none => ⟨[],[],.error .invalid bottom⟩
    | some sources =>
      let targets := r.program.sinks.map (fun s => s.ty.destination)
      let tests := (r.program.tests.zip r.tests).map fun (t,env) => testRun r.program r.context t env bottom
      let events := sources.flatMap Prod.fst ++ tests.flatMap Prod.fst
      ⟨targets,events,finish r sources tests events⟩

def eval (r : Request) : List RequestEvent × Result :=
  let run := execute r
  (run.requests,run.result)

end DanaCore
