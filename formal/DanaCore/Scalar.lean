import DanaCore.Numbers
import DanaCore.Wire.Base

namespace DanaCore

def display : Payload → String
  | .none => "none"
  | .int i => toString i
  | .bool b => toString b
  | .text s => s
  | .bytes bs => "Bytes(\"" ++ bytesHex bs ++ "\")"
  | .date d => "Date(\"" ++ showDate d ++ "\")"
  | .float b => showFloat b
  | .decimal n =>
    let f := fraction 18 (n.natAbs % 10^18)
    (if n < 0 then "-" else "") ++ toString (n.natAbs / 10^18) ++ (if f.isEmpty then ".0" else f)
  | .duration n =>
    "Duration(\"" ++ (if n < 0 then "-" else "") ++ "PT" ++ toString (n.natAbs / 1000000) ++
      fraction 6 (n.natAbs % 1000000) ++ "S\")"
  | .timestamp n =>
    let rest := (n % 86400000000).toNat
    let sec := rest / 1000000
    "Timestamp(\"" ++ showDate (n / 86400000000) ++ "T" ++ pad 2 (sec/3600) ++ ":" ++
      pad 2 (sec/60%60) ++ ":" ++ pad 2 (sec%60) ++ fraction 6 (rest%1000000) ++ "Z\")"

def payloadOrder : Payload → Payload → Ordering
  | .none,.none => .eq
  | .none,_ => .gt
  | _,.none => .lt
  | .int a,.int b | .decimal a,.decimal b | .date a,.date b
  | .timestamp a,.timestamp b | .duration a,.duration b => compare a b
  | .float a,.float b => compare (floatUnits a) (floatUnits b)
  | .bool a,.bool b => compare a b
  | .text a,.text b => compare a b
  | .bytes a,.bytes b => compare a.toList b.toList
  | _,_ => .eq

def unary : Unary → Payload → Except Code Payload
  | _,.none => .ok .none
  | .neg,.int n => intResult (-n)
  | .neg,.decimal n => .ok (.decimal (-n))
  | .neg,.float b => floatResult (-(floatUnits b)) 1
  | .not,.bool b => .ok (.bool (!b))
  | .trim,.text s =>
    let ws := fun c => [' ','\t','\n','\r'].contains c
    .ok (.text ((s.dropWhile ws).dropEndWhile ws).toString)
  | .lower,.text s => .ok (.text (s.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat+32) else c))
  | .empty,.text s => .ok (.bool s.isEmpty)
  | .coarsen,.date d =>
    let first := d-(calendar d).2.2+1
    if -719162 ≤ first && first ≤ 2932896 then .ok (.date first) else .error .arithmetic
  | .toDecimal,.int n => .ok (.decimal (n*scale))
  | .validateToken,.text s =>
    if !s.isEmpty && s.length ≤ 64 && s.toList.all (fun c => c.isAlphanum || c == '_')
    then .ok (.text s) else .error .validation
  | _,_ => .error .invalid

def binary : Binary → Payload → Payload → Except Code Payload
  | .eq,a,b => .ok (.bool (a == b))
  | .ne,a,b => .ok (.bool (a != b))
  | .default,.none,b => .ok b
  | .default,a,_ => .ok a
  | _,.none,_ | _,_,.none => .ok .none
  | .lt,a,b => .ok (.bool (payloadOrder a b == .lt))
  | .gt,a,b => .ok (.bool (payloadOrder a b == .gt))
  | .le,a,b => .ok (.bool (payloadOrder a b != .gt))
  | .ge,a,b => .ok (.bool (payloadOrder a b != .lt))
  | .and,.bool a,.bool b => .ok (.bool (a && b))
  | .or,.bool a,.bool b => .ok (.bool (a || b))
  | .contains,.text a,.text b => .ok (.bool (a.contains b))
  | op,a,b => arithmetic op a b

def evalExpr (row : List (String × Value)) (expr : Expr) : Except Code Value :=
  match expr with
  | .e ty _ _ _ term => do
    let v : Payload ← (match term with
      | .lit v => pure v.payload
      | .field n => match row.lookup n with
        | some v => pure v.payload
        | none => throw .invalid
      | .if c a b => do
        match (← evalExpr row c).payload with
        | .bool true => pure (← evalExpr row a).payload
        | .bool false => pure (← evalExpr row b).payload
        | _ => throw .invalid
      | .un op x => do unary op (← evalExpr row x).payload
      | .bin op x y => do
        let a := (← evalExpr row x).payload
        if (op == .and && a == .bool false) || (op == .or && a == .bool true) ||
            (op == .default && a != .none) then pure a
        else binary op a (← evalExpr row y).payload
      | .bucket x w => do
        match (← evalExpr row x).payload with
        | .none => pure .none
        | .int n => if w == 0 then throw .invalid else intResult (n/w*w)
        | _ => throw .invalid
      | .round x n => do
        match (← evalExpr row x).payload with
        | .none => pure .none
        | .decimal v =>
          let unit : Int := 10^(18-n)
          decimalResult (roundEven v unit * unit)
        | _ => throw .invalid
      | .interpolate s parts => do
        let pieces ← parts.attach.mapM fun pair => do
          return display (← evalExpr row pair.val.1).payload ++ pair.val.2
        pure (.text (s ++ String.join pieces)))
    return ⟨ty,v⟩
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  have h := List.sizeOf_lt_of_mem pair.property
  cases pair with
  | mk p _ => cases p; simp_all; omega

end DanaCore
