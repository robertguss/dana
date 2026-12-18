import DanaCore.Parse
import DanaCore.Pattern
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

def textSlice (s : String) (start len : Int) : String :=
  if len ≤ 0 then ""
  else String.ofList ((s.toList.drop start.toNat).take len.toNat)

def unary (op : Unary) (p : Payload) : Except Code Payload :=
  match p with
  | .none => .ok .none
  | _ =>
    match op with
    | .neg => match p with
      | .int n => intResult (-n)
      | .decimal n => .ok (.decimal (-n))
      | .float b => floatResult (-(floatUnits b)) 1
      | .duration n => durationResult (-n)
      | _ => .error .invalid
    | .not => match p with | .bool b => .ok (.bool (!b)) | _ => .error .invalid
    | .trim => match p with
      | .text s =>
        let ws := fun c => [' ','\t','\n','\r'].contains c
        .ok (.text ((s.dropWhile ws).dropEndWhile ws).toString)
      | _ => .error .invalid
    | .lower => match p with
      | .text s => .ok (.text (s.map fun c => if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat+32) else c))
      | _ => .error .invalid
    | .upper => match p with
      | .text s => .ok (.text (s.map fun c => if 'a' ≤ c && c ≤ 'z' then Char.ofNat (c.toNat-32) else c))
      | _ => .error .invalid
    | .len => match p with
      | .text s => .ok (.int (Int.ofNat (min s.length (2^63 - 1))))
      | _ => .error .invalid
    | .empty => match p with | .text s => .ok (.bool s.isEmpty) | _ => .error .invalid
    | .coarsen => match p with
      | .date d =>
        let first := d-(calendar d).2.2+1
        if -719162 ≤ first && first ≤ 2932896 then .ok (.date first) else .error .arithmetic
      | _ => .error .invalid
    | .year => match p with
      | .date d => .ok (.int (Int.ofNat (calendar d).1))
      | .timestamp t => .ok (.int (Int.ofNat (calendar (t / 86400000000)).1))
      | _ => .error .invalid
    | .month => match p with
      | .date d => .ok (.int (Int.ofNat (calendar d).2.1))
      | .timestamp t => .ok (.int (Int.ofNat (calendar (t / 86400000000)).2.1))
      | _ => .error .invalid
    | .day => match p with
      | .date d => .ok (.int (Int.ofNat (calendar d).2.2))
      | .timestamp t => .ok (.int (Int.ofNat (calendar (t / 86400000000)).2.2))
      | _ => .error .invalid
    | .hour => match p with
      | .timestamp t => .ok (.int (Int.ofNat ((t % 86400000000).toNat / 3600000000)))
      | _ => .error .invalid
    | .dow => match p with
      | .date d => .ok (.int ((d + 3) % 7 + 1))
      | .timestamp t => .ok (.int (((t / 86400000000) + 3) % 7 + 1))
      | _ => .error .invalid
    | .toDate => match p with
      | .timestamp t => .ok (.date (t / 86400000000))
      | _ => .error .invalid
    | .abs => match p with
      | .int n => intResult (if n < 0 then -n else n)
      | .decimal n => .ok (.decimal (Int.ofNat n.natAbs))
      | .float b => .ok (.float (UInt64.ofNat (b.toNat % 2^63)))
      | _ => .error .invalid
    | .floor => match p with
      | .decimal n => decimalResult ((n / scale) * scale)
      | .float b => .ok (.float (floatRoundInt false b))
      | _ => .error .invalid
    | .ceil => match p with
      | .decimal n => decimalResult (-((-n) / scale) * scale)
      | .float b => .ok (.float (floatRoundInt true b))
      | _ => .error .invalid
    | .toDecimal => match p with
      | .int n => .ok (.decimal (n*scale))
      | _ => .error .invalid
    | .toInt => match p with
      | .decimal n => intResult (n.tdiv scale)
      | .float b => intResult ((floatUnits b).tdiv (2^1074))
      | _ => .error .invalid
    | .toFloat => match p with
      | .int n => floatResult (n * 2^1074) 1
      | .decimal n => floatResult (n * 2^1074) scale
      | _ => .error .invalid
    | .validateToken => match p with
      | .text s =>
        if !s.isEmpty && s.length ≤ 64 && s.toList.all (fun c => c.isAlphanum || c == '_')
        then .ok (.text s) else .error .validation
      | _ => .error .invalid
    | .validatePattern pat => match p with
      | .text s =>
        if matchPattern pat s then .ok (.text s) else .error .validation
      | _ => .error .invalid
    | .tryParseInt => match p with | .text s => .ok (parseIntCanon s) | _ => .error .invalid
    | .tryParseDecimal => match p with | .text s => .ok (parseDecimalCanon s) | _ => .error .invalid
    | .tryParseFloat => match p with | .text s => .ok (parseFloatCanon s) | _ => .error .invalid
    | .tryParseBool => match p with | .text s => .ok (parseBoolCanon s) | _ => .error .invalid
    | .tryParseDate => match p with | .text s => .ok (parseDateCanon s) | _ => .error .invalid
    | .tryParseTimestamp => match p with | .text s => .ok (parseTimestampCanon s) | _ => .error .invalid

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
  | .startsWith,.text a,.text b => .ok (.bool (a.startsWith b))
  | .endsWith,.text a,.text b => .ok (.bool (a.endsWith b))
  | op,a,b => arithmetic op a b

def ternary : Ternary → Payload → Payload → Payload → Except Code Payload
  | _,.none,_,_ | _,_,.none,_ | _,_,_,.none => .ok .none
  | .replace,.text s,.text old,.text rep =>
    .ok (.text (if old.isEmpty then s else s.replace old rep))
  | .slice,.text s,.int start,.int len =>
    .ok (.text (textSlice s start len))
  | .split,.text s,.text sep,.int idx =>
    if sep.isEmpty || idx < 0 then .ok .none
    else match (s.splitOn sep)[idx.toNat]? with
      | some seg => .ok (.text seg)
      | none => .ok .none
  | _,_,_,_ => .error .invalid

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
      | .ter op a b c => do
        let va := (← evalExpr row a).payload
        let vb := (← evalExpr row b).payload
        let vc := (← evalExpr row c).payload
        ternary op va vb vc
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
