import DanaCore.Syntax

namespace DanaCore

inductive ColGrain where
  | current
  | fannedOut
  | nonAdditiveMean
  deriving DecidableEq, Repr, Inhabited

structure GrainMark where
  row : Bool := false
  fanned : Bool := false
  mean : Bool := false
  deriving Inhabited, BEq

private def GrainMark.combine (a b : GrainMark) : GrainMark :=
  ⟨a.row || b.row, a.fanned || b.fanned, a.mean || b.mean⟩

private def GrainMark.column (g : GrainMark) : GrainMark := { g with row := true }

private def GrainMark.classify (g : GrainMark) : ColGrain :=
  if g.fanned then .fannedOut else if g.mean then .nonAdditiveMean else .current

private def grainPrimitive (op : PrimOp) (args : List GrainMark) : GrainMark :=
  let g := args.foldl GrainMark.combine {}
  match args with
  | [a, b] =>
    let mul := match op with
      | .mulInt | .mulDec | .ext .mulFloat => true
      | _ => false
    let div := match op with
      | .divInt | .divDec | .ext .divFloat => true
      | _ => false
    if a.row && b.row && ((!a.fanned && !a.mean && b.fanned && (mul || div)) ||
      (a.fanned && !b.fanned && !b.mean && mul)) then { g with fanned := false } else g
  | _ => g

structure GrainAggregate where
  op : AggOp
  grain : ColGrain
  deriving Inhabited

def GrainAggregate.allowed (a : GrainAggregate) : Bool :=
  match a.grain, a.op with
  | .fannedOut, .sum | .fannedOut, .mean | .fannedOut, .stddev | .fannedOut, .variance => false
  | .nonAdditiveMean, .sum | .nonAdditiveMean, .mean => false
  | _, _ => true

private structure GrainTable where
  cols : List (Ident × GrainMark) := []
  keys : List (List Ident) := []
  grouped : List Ident := []
  singleton : Bool := false
  deriving Inhabited, BEq

private def GrainTable.ofSchema (tt : TableTy) : GrainTable :=
  { cols := tt.cols.map (fun c => (c.name, { row := true })) }

private def GrainTable.col (t : GrainTable) (name : Ident) : GrainMark :=
  (t.cols.lookup name).getD {}

private def GrainTable.put (t : GrainTable) (name : Ident) (mark : GrainMark) : GrainTable :=
  let cols := if t.cols.any (fun (n, _) => n == name)
    then t.cols.map (fun (n, g) => (n, if n == name then mark else g))
    else t.cols ++ [(name, mark)]
  { t with cols, keys := t.keys.filter (!·.contains name) }

private def GrainTable.keep (t : GrainTable) (p : Ident → Bool) : GrainTable :=
  { t with cols := t.cols.filter (p ∘ Prod.fst), keys := t.keys.filter (·.all p) }

private def GrainTable.rename (t : GrainTable) (pairs : List (Ident × Ident)) : GrainTable :=
  let rename := fun n => ((pairs.map Prod.swap).lookup n).getD n
  { t with
    cols := t.cols.map (fun (n, g) => (rename n, g))
    keys := t.keys.map (·.map rename)
    grouped := t.grouped.map rename }

private def GrainTable.uniqueOn (t : GrainTable) (cols : List Ident) : Bool :=
  t.singleton || t.keys.any (·.all cols.contains)

private def GrainTable.join (l r : GrainTable) (on : JoinOn) (suffixes : Suffixes)
    (fanL fanR keepL keepR : Bool) : GrainTable :=
  let r := match on with
    | .sameKeys keys => r.keep (!keys.contains ·)
    | .pairs _ => r
  let overlaps := l.cols.map Prod.fst |>.filter (fun n => r.cols.any (fun (m, _) => n == m))
  let cols := fun (t : GrainTable) (suffix : String) (fan : Bool) =>
    t.cols.map (fun (n, g) => (if overlaps.contains n then n ++ suffix else n,
      { g with fanned := g.fanned || fan }))
  let keys (t : GrainTable) (suffix : String) (fan keep : Bool) : List (List Ident) :=
    if fan || !keep then [] else
      t.keys.map (fun key => key.map (fun n => if overlaps.contains n then n ++ suffix else n))
  let (sl, sr) := suffixes.getD ("", "")
  { cols := cols l sl fanL ++ cols r sr fanR
    keys := keys l sl fanL keepL ++ keys r sr fanR keepR
    singleton := l.singleton && r.singleton }

private def GrainTable.merge (l r : GrainTable) : GrainTable :=
  let cols := l.cols.map (fun (n, g) => (n, g.combine ((r.cols.lookup n).getD {})))
    ++ r.cols.filter (fun (n, _) => (l.cols.lookup n).isNone)
  { l with cols, keys := l.keys.filter r.keys.contains, singleton := l.singleton && r.singleton }

private inductive GrainValue where
  | value (mark : GrainMark) (table : Option GrainTable) (fields : List GrainValue)
      (closures : List (List (Ident × LTy) × Expr × List (Ident × GrainValue)))
  deriving BEq

private def GrainValue.empty : GrainValue := .value {} none [] []

instance : Inhabited GrainValue := ⟨GrainValue.empty⟩

private def GrainValue.scalar (mark : GrainMark) : GrainValue := .value mark none [] []

private def GrainValue.mark : GrainValue → GrainMark
  | .value m _ _ _ => m

private def GrainValue.table? : GrainValue → Option GrainTable
  | .value _ t _ _ => t

private def GrainValue.fields : GrainValue → List GrainValue
  | .value _ _ fs _ => fs

private def GrainValue.closures : GrainValue → List (List (Ident × LTy) × Expr × List (Ident × GrainValue))
  | .value _ _ _ cs => cs

private def GrainValue.withMark : GrainValue → GrainMark → GrainValue
  | .value _ t fs cs, g => .value g t fs cs

private def GrainValue.ofTable (t : GrainTable) : GrainValue :=
  .value {} (some t) [] []

private def GrainValue.ofTy (fuel : Nat) (ty : Ty) : GrainValue :=
  match fuel with
  | 0 => .empty
  | n + 1 => match ty with
    | .table tt => .ofTable (.ofSchema tt)
    | .tuple ts => .value {} none (ts.map (fun t => ofTy n t.ty)) []
    | _ => .empty

private def GrainValue.merge (fuel : Nat) (l r : GrainValue) : GrainValue :=
  match fuel with
  | 0 => .scalar (l.mark.combine r.mark)
  | n + 1 =>
    let table := match l.table?, r.table? with
      | some a, some b => some (a.merge b)
      | a, b => a.or b
    let fields := (List.zipWith (merge n) l.fields r.fields)
      ++ l.fields.drop r.fields.length ++ r.fields.drop l.fields.length
    let closures := r.closures.foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) l.closures
    .value (l.mark.combine r.mark) table fields closures

private abbrev GrainEnv := List (Ident × GrainValue)

private structure GrainCallState where
  args : GrainValue
  output : GrainValue := .empty
  recurred : Bool := false

private structure GrainState where
  observations : List GrainAggregate := []
  calls : List (Ident × GrainCallState) := []
  jumps : List (Ident × Option GrainValue) := []

private abbrev GrainM := StateT GrainState (Except String)

private def observe (op : AggOp) (mark : GrainMark) : GrainM GrainMark := do
  modify (fun state => { state with observations := ⟨op, mark.classify⟩ :: state.observations })
  return { row := true, mean := op == .mean }

private def grainVar (env : GrainEnv) (name : Ident) : GrainValue :=
  (env.lookup name).getD .empty

private def joinKeys (on : JoinOn) : List Ident × List Ident :=
  match on with
  | .sameKeys keys => (keys, keys)
  | .pairs keys => keys.unzip

private def crossKeys (l r : Plan) (on : JoinOn) : Bool :=
  match on with
  | .sameKeys [key] =>
    let constant := fun p => match p with
      | .derive _ [.colExpr name (.lit _)] => name == key
      | _ => false
    constant l && constant r
  | _ => false

private def unalign (fuel : Nat) (plan : Plan) : Plan :=
  match fuel, plan with
  | n + 1, .select p _ | n + 1, .derive p _ | n + 1, .rename p _ => unalign n p
  | _, p => p

private def fullJoinBranch (fuel : Nat) (l r : Plan) : Option Plan :=
  match unalign fuel l, unalign fuel r with
  | join@(.join .leftMany a b ab _), .join .anti c d cd _ =>
    let (aKeys, bKeys) := joinKeys ab
    let (cKeys, dKeys) := joinKeys cd
    if a == d && b == c && aKeys == dKeys && bKeys == cKeys then some join else none
  | _, _ => none

private def hostGrain (prog : Program) (op : HostOp) : GrainValue :=
  let source := fun name =>
    (prog.findSchema? name).map (fun s => GrainValue.ofTable (.ofSchema s.schema))
    |>.getD (.empty)
  let read := fun n => GrainValue.value {} none [source n, .empty] []
  match op with
  | .readCsv n | .ext (.readCsvEx n _ _ _) | .ext (.readXlsx n _) | .ext (.readJsonl n) => read n
  | .ext (.readParquetVerified n) => source n
  | .readParquet t | .readArrow t | .rawSqlQuery _ t => .ofTable (.ofSchema t)
  | _ => .empty

private def exprPrimitive (op : PrimOp) (vs : List GrainValue) : GrainM GrainValue := do
  let v := vs.headD .empty
  let agg := fun op col => do
    let mark ← observe op ((v.table?.getD {}).col col)
    pure (GrainValue.scalar mark)
  match op with
  | .ext (.tableColSum col) => agg .sum col
  | .ext (.tableColMean col) => agg .mean col
  | .ext (.tableColStddev col) => agg .stddev col
  | .ext (.tableCoerce schema) =>
    match v.table? with
    | none => return v
    | some t => return .ofTable { t with
        cols := schema.cols.map (fun c => (c.name, t.col c.name))
        keys := t.keys.filter (·.all (fun name => schema.cols.any (fun col => col.name == name))) }
  | .upcastLTy _ | .someVal _ | .okVal _ => return v
  | .ext (.tableFirstBang _) | .ext (.tableRowsToList _) =>
    return .value {} none ((v.table?.getD {}).cols.map (fun (_, g) => .scalar g)) []
  | .ext (.recordField _ _ index) => return v.fields[index]?.getD .empty
  | _ => return .scalar (grainPrimitive op (vs.map GrainValue.mark))

mutual
private def grainCall (fuel : Nat) (prog : Program) (active : List Ident)
    (name : Ident) (vals : List GrainValue) : GrainM GrainValue :=
  match fuel with
  | 0 => throw "grain analysis exhausted"
  | n + 1 => do
    let args := GrainValue.value {} none vals []
    let state ← get
    if let some call := state.calls.lookup name then
      modify (fun s => { s with calls := s.calls.map (fun (id, c) =>
        (id, if id == name then { c with args := c.args.merge n args, recurred := true } else c)) })
      return call.output
    match prog.findFun? name with
    | none => return .empty
    | some fn =>
      modify (fun s => { s with calls := (name, { args := args }) :: s.calls })
      let value ← grainCallLoop n prog active fn
      modify (fun s => { s with calls := s.calls.drop 1 })
      return value

private def grainCallLoop (fuel : Nat) (prog : Program) (active : List Ident)
    (fn : FunDecl) : GrainM GrainValue :=
  match fuel with
  | 0 => throw "recursive grain analysis did not converge"
  | n + 1 => do
    let some (_, last) := (← get).calls.head? | throw "missing grain call frame"
    let result ← grainExpr n prog active ((fn.params.map Prod.fst).zip last.args.fields) fn.body
    let some (name, next) := (← get).calls.head? | throw "missing grain call frame"
    if !next.recurred then return result
    let output := next.output.merge n result
    if next.args == last.args && next.output == output then return output
    modify (fun s => { s with calls := (name, { next with output := output }) :: s.calls.drop 1 })
    grainCallLoop n prog active fn

private def grainJoinLoop (fuel : Nat) (prog : Program) (active : List Ident) (env : GrainEnv)
    (params : List (Ident × LTy)) (rhs : Expr) (result : GrainValue) : GrainM GrainValue :=
  match fuel with
  | 0 => throw "loop grain analysis did not converge"
  | n + 1 => do
    let some (_, some args) := (← get).jumps.head? | return result
    let next ← grainExpr n prog active (((params.map Prod.fst).zip args.fields) ++ env) rhs
    let result := result.merge n next
    if (← get).jumps.head?.any (fun (_, next) => next == some args) then return result
    grainJoinLoop n prog active env params rhs result

private def grainRow (fuel : Nat) (prog : Program) (active : List Ident)
    (env : GrainEnv) (t : GrainTable) (row : RowExpr) : GrainM GrainMark :=
  match fuel with
  | 0 => throw "grain analysis exhausted"
  | n + 1 => do
    let go := grainRow n prog active env t
    match row with
    | .col name => return t.col name
    | .outerVar name => return (grainVar env name).mark
    | .lit _ | .constRef _ => return {}
    | .prim op args => return grainPrimitive op (← args.mapM go)
    | .callPure name args =>
      return (← grainCall n prog active name (← args.mapM (fun e => do
        pure (.scalar (← go e))))).mark
    | .ifE c a b => return (← go c).combine ((← go a).combine (← go b))
    | .coalesce a b => return (← go a).combine (← go b)

private def grainExpr (fuel : Nat) (prog : Program) (active : List Ident)
    (env : GrainEnv) (expr : Expr) : GrainM GrainValue :=
  match fuel with
  | 0 => throw "grain analysis exhausted"
  | n + 1 => do
    let go := grainExpr n prog active env
    match expr with
    | .var name => return grainVar env name
    | .rel p => return .ofTable (← grainPlan n prog active env none p)
    | .tableLit tt rows => return .ofTable { GrainTable.ofSchema tt with singleton := rows.length <= 1 }
    | .letE name lty a b =>
      let value ← go a
      let value := match value.table?, lty.ty with
        | none, .table t => .ofTable (.ofSchema t)
        | _, _ => value
      let env := (name, value) :: env
      let env := match a with
        | .prim (.promiseUnique key) [.var var] =>
          match (grainVar env var).table? with
          | some t => (var, .ofTable { t with keys := key :: t.keys }) :: env
          | none => env
        | _ => env
      grainExpr n prog active env b
    | .ifE c a b =>
      let cond ← go c
      let branches := (← go a).merge n (← go b)
      return branches.withMark (branches.mark.combine cond.mark)
    | .caseE scrut arms =>
      let input ← go scrut
      let result ← arms.foldlM (init := GrainValue.empty) (fun acc (.mk ctor names body) => do
        let vals := names.zipIdx.map (fun (name, i) =>
          (name, if ctor == "Ok" || ctor == "Some" then input
            else input.fields[i]?.getD (.scalar input.mark)))
        return acc.merge n (← grainExpr n prog active (vals ++ env) body))
      return result.withMark (result.mark.combine input.mark)
    | .join label params rhs body =>
      modify (fun s => { s with jumps := (label, none) :: s.jumps })
      let value ← go body
      let value ← grainJoinLoop n prog active env params rhs value
      modify (fun s => { s with jumps := s.jumps.drop 1 })
      return value
    | .call name args => grainCall n prog active name (← args.mapM go)
    | .lam params _ _ body => return .value {} none [] [(params, body, env)]
    | .app fn args =>
      let function ← go fn
      let values ← args.mapM go
      function.closures.foldlM (init := GrainValue.empty) (fun acc (params, body, captured) => do
        let result ← grainExpr n prog active (((params.map Prod.fst).zip values) ++ captured) body
        return acc.merge n result)
    | .jump label args =>
      let value := GrainValue.value {} none (← args.mapM go) []
      modify (fun s =>
        let rec extend : List (Ident × Option GrainValue) → List (Ident × Option GrainValue)
          | [] => []
          | (id, old) :: rest =>
            if id == label then (id, some (old.map (fun prev => prev.merge n value) |>.getD value)) :: rest
            else (id, old) :: extend rest
        { s with jumps := extend s.jumps })
      return .empty
    | .tuple args | .ctor _ _ args => return .value {} none (← args.mapM go) []
    | .proj tup i => return (← go tup).fields[i]?.getD .empty
    | .prim op args => exprPrimitive op (← args.mapM go)
    | .host op args =>
      let _ ← args.mapM go
      return hostGrain prog op
    | .fail detail | .stop _ (some detail) =>
      let _ ← go detail
      return .empty
    | .lit _ | .constRef _ | .stop _ none => return .empty

private def grainPlan (fuel : Nat) (prog : Program) (active : List Ident)
    (env : GrainEnv) (full : Option Plan) (plan : Plan) : GrainM GrainTable :=
  match fuel with
  | 0 => throw "grain analysis exhausted"
  | n + 1 => do
    let go := grainPlan n prog active env full
    let eval := grainExpr n prog active env
    let row := fun t => grainRow n prog active env t
    match plan with
    | .sourceExpr expr => return (← eval expr).table?.getD {}
    | .sourceDB cap _ tt =>
      let _ ← eval cap
      return .ofSchema tt
    | .select p cs =>
      let t ← go p
      return { t with
        cols := cs.map (fun name => (name, t.col name))
        keys := t.keys.filter (·.all cs.contains) }
    | .drop p cs => return (← go p).keep (!cs.contains ·)
    | .rename p pairs => return (← go p).rename pairs
    | .derive p items =>
      let input ← go p
      items.foldlM (init := input) (fun t item => do
        match item with
        | .colExpr name expr => return t.put name (← row t expr)
        | .bucketCol name src _ _ | .coarsenCol name src _ _ => return t.put name (t.col src))
    | .distinct p cs | .dedupeBy p cs _ _ =>
      let t ← go p
      let keys := if cs.isEmpty then t.cols.map Prod.fst else cs
      return { t with
        cols := t.cols.map (fun (k, g) => (k, { g with fanned := false }))
        keys := keys :: t.keys }
    | .limit p limit =>
      let t ← go p
      return { t with singleton := t.singleton || limit <= 1 }
    | .join kind l r on suffixes =>
      let left ← go l
      let right ← go r
      let (lk, rk) := joinKeys on
      let rightUnique := right.uniqueOn rk
      let leftUnique := left.uniqueOn lk
      let keepL := rightUnique || kind == .innerOne || kind == .leftOne ||
        kind == .innerManyToOne || kind == .leftManyToOne
      let keepR := match kind with
        | .leftMany | .leftManyToOne | .leftOne => false
        | _ => leftUnique || kind == .innerOne
      let join := fun a b => left.join right on suffixes a b keepL keepR
      if full.any (· == plan) then return join (!rightUnique) (!leftUnique)
      if kind == .innerMany && crossKeys l r on then return join (!right.singleton) (!left.singleton)
      match kind with
      | .semi | .anti => return left
      | .innerMany | .leftMany => return join true false
      | .innerManyToOne | .leftManyToOne => return join false true
      | .innerOne | .leftOne => return join false false
    | .union l r =>
      let left ← grainPlan n prog active env (fullJoinBranch n l r) l
      let merged := left.merge (← go r)
      return { merged with keys := [], singleton := false }
    | .groupBy p keys =>
      let t ← go p
      return { t with grouped := keys }
    | .summarize p aggs _ =>
      let t ← go p
      let g : GrainTable := {
        cols := t.grouped.map (fun name => (name, { row := true }))
        keys := [t.grouped]
        singleton := t.grouped.isEmpty }
      aggs.foldlM (init := g) (fun out a => do
        let mark ← a.arg.mapM (row t)
        return out.put a.name (← observe a.op (mark.getD {})))
    | .summaryPost p derives drops =>
      let t ← go p
      let out ← derives.foldlM (init := t) (fun out (name, expr, _) => do
        return out.put name (← row out expr))
      return out.keep (!drops.contains ·)
    | .window p items =>
      let t ← go p
      return items.foldl (fun out item =>
        out.put item.name (match item.fn with
          | .lag col _ | .lead col _ | .runningSum col => out.col col
          | .rollingMean col _ => { out.col col with mean := false }
          | .rowNumber | .rank _ => { row := true })) t
    | .unnest p col _ =>
      let t ← go p
      return { t with
        keys := []
        singleton := false
        cols := t.cols.map (fun (name, g) => (name, { g with fanned := g.fanned || name != col })) }
    | .pivotLonger p cs name vals _ _ =>
      let t ← go p
      let mark : GrainMark := {
        row := true
        fanned := cs.any (fun name => (t.col name).fanned)
        mean := cs.any (fun name => (t.col name).mean) }
      let cols := (t.keep (!cs.contains ·)).cols.map (fun (name, g) => (name, { g with fanned := true }))
      let t := { t with cols, keys := [], singleton := false }
      return (t.put name { row := true }).put vals mark
    | .pivotWider p names vals cs _ =>
      let t ← go p
      return cs.foldl (fun out name => out.put name (t.col vals))
        (t.keep (fun name => name != names && name != vals))
    | .fillGaps p _ _ _ _ =>
      let t ← go p
      return { t with keys := [], singleton := false }
    | .pseudonymize p col secret _ _ =>
      let _ ← eval secret
      let t ← go p
      return { t with keys := t.keys.filter (!·.contains col) }
    | .redact p col _ => return (← go p).put col {}
    | .shuffle p seed =>
      let _ ← eval seed
      go p
    | .filter p _ | .sort p _ | .suppressSmallGroups p _ _ _
    | .suppressSmallCells p _ _ _ | .crosstab p _ _ _ _ => go p
end

def programGrainAggregates (prog : Program) : Except String (List GrainAggregate) := do
  let (_, state) ← (prog.funs.forM (fun (fn : FunDecl) => do
    let args := fn.params.map (fun (param : Ident × LTy) => GrainValue.ofTy 16384 param.2.ty)
    let _ ← grainCall 16384 prog [] fn.name args
    pure ())).run {}
  return state.observations

def checkProgramGrain (prog : Program) : Except String Unit := do
  let observations ← programGrainAggregates prog
  if observations.all GrainAggregate.allowed then pure ()
  else throw "aggregate violates column grain (E0205)"

theorem checkProgramGrain_safe {prog : Program} {observations : List GrainAggregate}
    (h : checkProgramGrain prog = .ok ())
    (he : programGrainAggregates prog = .ok observations) :
    ∀ a ∈ observations,
      (a.grain = .fannedOut →
        a.op ≠ .sum ∧ a.op ≠ .mean ∧ a.op ≠ .stddev ∧ a.op ≠ .variance) ∧
      (a.grain = .nonAdditiveMean → a.op ≠ .sum ∧ a.op ≠ .mean) := by
  have hall : observations.all GrainAggregate.allowed = true := by
    unfold checkProgramGrain at h
    rw [he] at h
    cases hc : observations.all GrainAggregate.allowed <;>
      simp_all [bind, Except.bind, pure, Except.pure, throw]
  intro a hm
  have ha := List.all_eq_true.mp hall a hm
  rcases a with ⟨op, grain⟩
  cases op <;> cases grain <;> simp_all [GrainAggregate.allowed]

end DanaCore
