import DanaCore.PlanType
import DanaCore.Scalar

namespace DanaCore

abbrev Rows := List (List Value)

def project (names selected : List String) (row : List Value) : List Value :=
  selected.filterMap (fun n => (names.zip row).lookup n)

def rowOrder (names : List String) (a b : List Value) : List Order → Ordering
  | [] => .eq
  | o::os =>
    match (names.zip a).lookup o.name,(names.zip b).lookup o.name with
    | some x,some y =>
      let c := payloadOrder x.payload y.payload
      if c == .eq then rowOrder names a b os
      else if o == .desc o.name && x.payload != .none && y.payload != .none then c.swap else c
    | _,_ => .eq

def matchesOn (left right ns : List String) (x y : List Value) : Bool :=
  let k := project left ns x
  !k.any (·.payload == .none) && k.map Value.payload == (project right ns y).map Value.payload

def joinPartners (kind : Kind) (hits : List α) : List (Option α) :=
  match kind with
  | .semi => if hits.isEmpty then [] else [none]
  | .anti => if hits.isEmpty then [none] else []
  | _ => if kind.outer && hits.isEmpty then [none] else hits.map some

def joined (kind : Kind) (right : TableTy) (ns : List String) (x : List Value)
    (partner : Option (List Value)) : List Value :=
  let rest := right.fields.filter fun f => !ns.contains f.name
  match partner with
  | none => if kind.outer then x ++ rest.map (fun f => ⟨⟨f.ty.base,true⟩,.none⟩) else x
  | some y =>
    let values := project right.names (rest.map Field.name) y
    x ++ if kind.outer then values.map (fun v => {v with ty := ⟨v.ty.base,true⟩}) else values

def joinRow (kind : Kind) (left right : TableTy) (ns : List String) (ys : Rows) (x : List Value) : Rows :=
  (joinPartners kind (ys.filter (matchesOn left.names right.names ns x))).map (joined kind right ns x)

def firstPer (key : α → List Value) : List α → List α
  | [] => []
  | x::xs => x :: firstPer key (xs.filter (fun y => key y != key x))
termination_by xs => xs.length
decreasing_by simp_wf; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def groupKeys (names ns : List String) (rows : Rows) :=
  if ns.isEmpty then [[]] else firstPer id (rows.map (project names ns))

def partitions (names ns : List String) (rows : Rows) : List (List Value × Rows) :=
  (groupKeys names ns rows).map fun k => (k,rows.filter fun r => project names ns r == k)

def argument (names : List String) (r : List Value) : Option Expr → Except Code Payload
  | none => .ok (.bool true)
  | some e => do return (← evalExpr (names.zip r) e).payload

def arguments (names : List String) (arg : α → Option Expr) (ops : List α) (r : List Value) :=
  ops.mapM fun x => argument names r (arg x)

def column (args : List (List Payload)) (j : Nat) := args.filterMap (fun vs => vs[j]?)

def summaryValue (args : List (List Payload)) (entry : NamedAgg × Nat) : Except Code Value := do
  let ((_,a),j) := entry
  return ⟨a.output,← reduce a a.output.base (column args j)⟩

def summarize (t : TableTy) (ns : List String) (aggs : List NamedAgg) (rows : Rows) : Except Code Rows := do
  let args ← rows.mapM (arguments t.names (fun x => x.2.arg) aggs)
  let key := project t.names ns
  (partitions t.names ns rows).mapM fun (k,_) => do
    let group := (rows.zip args).filter (fun (r,_) => key r == k)
    return k ++ (← aggs.zipIdx.mapM (summaryValue (group.map Prod.snd)))

def longer (t : TableTy) (cols : List String) (rows : Rows) : Rows :=
  let keep := t.names.filter (!cols.contains ·)
  rows.flatMap fun r => cols.map fun c =>
    project t.names keep r ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r

def validatePivot (t : TableTy) (n : String) (keep cols : List String) :
    Rows → List (List Value × String) → Except Code Unit
  | [],_ => .ok ()
  | r::rs,seen =>
    match project t.names [n] r with
    | [⟨_,.text c⟩] =>
      let cell := (project t.names keep r,c)
      if !cols.contains c || seen.contains cell then .error .pivot
      else validatePivot t n keep cols rs (cell::seen)
    | _ => .error .pivot

def spreadCell (t : TableTy) (keep : List String) (n v : String) (rows : Rows)
    (ty : ScalarTy) (k : List Value) (c : String) : Value :=
  let found := rows.find? fun r => project t.names keep r == k &&
    (project t.names [n] r).map Value.payload == [.text c]
  let value := found.bind (fun r => (project t.names [v] r).head?)
  ⟨ty,(value.map Value.payload).getD .none⟩

def wider (t : TableTy) (n v : String) (cols : List String) (rows : Rows) : Except Code Rows := do
  let keep := t.names.filter (fun x => x != n && x != v)
  let ty := ScalarTy.mk (← t.lookup v).ty.base true
  validatePivot t n keep cols rows []
  let keys := firstPer id (rows.map (project t.names keep))
  return keys.map fun k => k ++ cols.map (spreadCell t keep n v rows ty k)

def windowPayload (w : Win) (k rank : Nat) (values : List Payload) : Except Code Payload :=
  let frame := values.take (k+1)
  match w with
  | .rowNumber => intResult (k+1)
  | .rank => intResult (rank+1)
  | .lag _ => pure (if k == 0 then .none else frame[k-1]?.getD .none)
  | .lead _ => pure (values[k+1]?.getD .none)
  | .runningSum e => reduce (.sum e) w.output.base frame
  | .rollingMean e n => reduce (.mean e) w.output.base (frame.drop (k+1-n))

def windowValue (args : List (List Payload)) (k rank : Nat) (entry : NamedWin × Nat) : Except Code Value := do
  let ((_,w),j) := entry
  return ⟨w.output,← windowPayload w k rank (column args j)⟩

def windowOrder (t : TableTy) (ns : List String) (orders : List Order) (rows : Rows) (r : List Value) :=
  let key := project t.names ns
  let group := rows.zipIdx.filter (fun (x,_) => key x == key r)
  group.mergeSort (fun a b => rowOrder t.names a.1 b.1 orders != .gt)

def windowRows (t : TableTy) (ns : List String) (orders : List Order)
    (wins : List NamedWin) (rows : Rows) : Except Code Rows := do
  let args ← rows.mapM (arguments t.names (fun x => x.2.arg) wins)
  rows.zipIdx.mapM fun (r,i) => do
    let sorted := windowOrder t ns orders rows r
    let k := sorted.findIdx (·.2 == i)
    let rank := sorted.findIdx fun x => rowOrder t.names x.1 r orders == .eq
    let ordered := sorted.filterMap fun x => args[x.2]?
    return r ++ (← wins.zipIdx.mapM (windowValue ordered k rank))

def complementPick (k hiddenCount hiddenSum : Nat)
    (survivors : List (Nat × Nat × String)) (extra : List Nat) : List Nat :=
  if hiddenCount ≥ 2 && hiddenSum ≥ k + hiddenCount - 1 then extra
  else match survivors with
  | [] => extra
  | (idx, c, _) :: rest =>
    complementPick k (hiddenCount + 1) (hiddenSum + c) rest (idx :: extra)

def complement (k : Nat) (counts : List (Nat × String)) : List Bool :=
  let indexed := counts.zipIdx.map fun ((c, key), idx) => (idx, c, key)
  let failed := indexed.filter (fun x => x.2.1 < k)
  if failed.isEmpty then counts.map (fun _ => false)
  else
    let hiddenCount := failed.length
    let hiddenSum := failed.foldl (fun acc x => acc + x.2.1) 0
    let survivors := (indexed.filter (fun x => x.2.1 ≥ k)).mergeSort
      (fun a b => a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2))
    let extra := complementPick k hiddenCount hiddenSum survivors []
    indexed.map fun (idx, c, _) => c < k || extra.contains idx

def maskedValue (drop : Bool) (cols : Option (List String)) (aggs : List NamedAgg)
    (hide : String → Bool) (pair : Field × Value) : Value :=
  let (f,v) := pair
  if maskable drop cols aggs f.name then
    ⟨⟨f.ty.base,true⟩,if hide f.name then .none else v.payload⟩
  else v

def maskRows (t : TableTy) (drop : Bool) (cols : Option (List String)) (aggs : List NamedAgg)
    (flags : List (List Bool)) (summary : Rows) : Rows :=
  summary.zipIdx.filterMap fun (r,g) =>
    let hide := flags.any (fun xs => xs[g]?.getD false)
    if drop && hide then none else
    let hidden := fun n => match cols with
      | none => hide
      | some _ => (flags[(aggs.map Prod.fst).idxOf n + 1]?.bind (fun xs => xs[g]?)).getD false
    some ((t.fields.zip r).map (maskedValue drop cols aggs hidden))

def contributesValue (a : Agg) (v : Payload) : Bool :=
  match a with | .countIf _ => v == .bool true | _ => v != .none

def suppressionFlags (t : TableTy) (ns : List String) (aggs : List NamedAgg) (rows summary : Rows)
    (k : Nat) (person : String) : Except Code (List (List Bool)) := do
  (none :: aggs.map (fun x => some x.2)).mapM fun measure => do
    let counts ← summary.mapM fun r => do
      let key := r.take ns.length
      let group := rows.filter (fun x => project t.names ns x == key)
      let contributors ← group.filterM fun x => do
        let some a := measure | return true
        let some e := a.arg | return true
        let v := (← evalExpr (t.names.zip x) e).payload
        return contributesValue a v
      return ((contributors.map (project t.names [person])).eraseDups.length,(put key).render)
    return complement k counts

def suppress (p : Program) (bags : Array Rows) (j k : Nat) (person : String)
    (drop : Bool) (cols : Option (List String)) : Except Code Rows := do
  let some q := p.plans[j]? | throw .invalid
  let .summarize base ns aggs := q.op | throw .invalid
  let some t := p.plans[base]?.map Plan.ty | throw .invalid
  let some rows := bags[base]? | throw .invalid
  let some summary := bags[j]? | throw .invalid
  let flags ← suppressionFlags t ns aggs rows summary k person
  return maskRows q.ty drop cols aggs flags summary

def shuffleRows (i : Nat) (xs : Rows) (perms : List Permutation) : Except Code Rows :=
  match perms.filter (fun (k,n,_) => k == i && n == xs.length) with
  | [(_,_,perm)] =>
    if perm.mergeSort == List.range xs.length then .ok (perm.filterMap (fun k => xs[k]?))
    else .error .invalid
  | _ => .error .invalid

def whereRows (names : List String) (e : Expr) : Rows → Except Code Rows
  | [] => .ok []
  | r::rs =>
    match evalExpr (names.zip r) e with
    | .error code => .error code
    | .ok v =>
      match whereRows names e rs with
      | .error code => .error code
      | .ok rest => .ok (if v.payload == .bool true then r::rest else rest)

def pseudonymCell (macs : List MacEntry) (n key : String) (version : Nat)
    (pair : String × Value) : Except Code Value := do
  let (field,v) := pair
  if field != n then return v
  let [m] := macs.filter (fun m => m.key == key && m.version == version && m.field == n && m.value == v)
    | throw .invalid
  return ⟨⟨.text,false⟩,.text (toString version ++ "-" ++ bytesHex m.digest)⟩

def evalPlan (p : Program) (i : Nat) (q : Plan) (inputs : Array (Rows × Rows))
    (bags : Array Rows) (perms : List Permutation) (macs : List MacEntry) : Except Code Rows := do
  let rows := fun (j : Nat) => match bags[j]? with
    | some r => Except.ok r | none => Except.error Code.invalid
  let ty := fun (j : Nat) => match p.plans[j]? with
    | some v => Except.ok v.ty | none => Except.error Code.invalid
  match q.op with
  | .read j arm =>
    let some (good,bad) := inputs[j]? | throw .invalid
    return if arm == .ok then good else bad
  | .select j _ | .drop j _ => return (← rows j).map (project (← ty j).names q.ty.names)
  | .rename j _ => rows j
  | .limit j n => return (← rows j).take n
  | .where j e =>
    let names := (← ty j).names
    whereRows names e (← rows j)
  | .derive j assignments =>
    let names := (← ty j).names
    (← rows j).mapM fun r => do
      let original := names.zip r
      let updates ← assignments.mapM fun (n,e) => do return (n,← evalExpr original e)
      return q.ty.names.filterMap (fun n => (updates ++ original).lookup n)
  | .sort j orders =>
    let names := (← ty j).names
    return (← rows j).mergeSort fun a b => rowOrder names a b orders != .gt
  | .distinct j => return firstPer id (← rows j)
  | .dedupe j ns => return firstPer (project (← ty j).names ns) (← rows j)
  | .window j ns os ws => windowRows (← ty j) ns os ws (← rows j)
  | .wider j n v cs => wider (← ty j) n v cs (← rows j)
  | .longer j cs _ _ => return longer (← ty j) cs (← rows j)
  | .summarize j ns aggs => summarize (← ty j) ns aggs (← rows j)
  | .union a b => return (← rows a) ++ (← rows b)
  | .join k a b ns => return (← rows a).flatMap (joinRow k (← ty a) (← ty b) ns (← rows b))
  | .redact j ns =>
    let names := (← ty j).names
    return (← rows j).map fun r => (names.zip r).map fun (n,v) =>
      if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v
  | .shuffle j => shuffleRows i (← rows j) perms
  | .groups j k n mode => suppress p bags j k n (mode == .drop) none
  | .cells j k n cols => suppress p bags j k n false (some cols)
  | .declassify j .. => rows j
  | .pseudonymize j n key version =>
    let names := (← ty j).names
    (← rows j).mapM fun r => (names.zip r).mapM (pseudonymCell macs n key version)

end DanaCore
