import DanaCore.Numbers

namespace DanaCore

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def parseDigits (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all isDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

private def parseNoLeadZero (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | ['0'] => some 0
  | '0' :: _ => none
  | _ => parseDigits cs

private def splitSign (cs : List Char) : Bool × List Char :=
  match cs with
  | '-' :: xs => (true, xs)
  | xs => (false, xs)

private def splitChar (sep : Char) (cs : List Char) : List Char × Option (List Char) :=
  let rec go (acc : List Char) : List Char → List Char × Option (List Char)
    | [] => (acc.reverse, none)
    | c :: rest => if c == sep then (acc.reverse, some rest) else go (c :: acc) rest
  go [] cs

private def splitExp (cs : List Char) : List Char × Option (List Char) :=
  let rec go (acc : List Char) : List Char → List Char × Option (List Char)
    | [] => (acc.reverse, none)
    | c :: rest => if c == 'e' || c == 'E' then (acc.reverse, some rest) else go (c :: acc) rest
  go [] cs

private def signedNat (neg : Bool) (n : Nat) : Int :=
  if neg then -(Int.ofNat n) else Int.ofNat n

def parseIntCanon (s : String) : Payload :=
  let (_, rest) := splitSign s.toList
  let neg := (splitSign s.toList).1
  match parseNoLeadZero rest with
  | none => .none
  | some n =>
    let v : Int := signedNat neg n
    if -(2^63) ≤ v && v < 2^63 then .int v else .none

private def parseDecimalCoeff (rest : List Char) : Option Nat :=
  match splitChar '.' rest with
  | (whole, none) =>
    match parseNoLeadZero whole with
    | some w => some (w * 10^18)
    | none => none
  | (whole, some frac) =>
    if frac.isEmpty || frac.length > 18 then none
    else match parseNoLeadZero whole, parseDigits frac with
      | some w, some f => some (w * 10^18 + f * 10^(18 - frac.length))
      | _, _ => none

def parseDecimalCanon (s : String) : Payload :=
  let (neg, rest) := splitSign s.toList
  match parseDecimalCoeff rest with
  | none => .none
  | some c =>
    let v : Int := signedNat neg c
    if v.natAbs < 2^127 then .decimal v else .none

private def parseExpCapped (limit : Nat) (cs : List Char) : Option Int :=
  let (eneg, digits) := match cs with
    | '+' :: xs => (false, xs)
    | '-' :: xs => (true, xs)
    | xs => (false, xs)
  if digits.isEmpty || !digits.all isDigit then none
  else
    let mag := digits.foldl (fun acc c =>
      let next := acc * 10 + (c.toNat - '0'.toNat)
      if next > limit then limit else next) 0
    some (if eneg then -(Int.ofNat mag) else Int.ofNat mag)

private def validFloatMantissa (whole : List Char) (fracOpt : Option (List Char)) : Bool :=
  let validWhole := match whole with
    | [] => false
    | ['0'] => true
    | '0' :: _ => false
    | _ => whole.all isDigit
  let validFrac := match fracOpt with
    | none => true
    | some f => !f.isEmpty && f.all isDigit
  validWhole && validFrac

def floatOrNone (a b : Int) : Payload :=
  match floatResult a b with
  | .ok (.float bits) => .float bits
  | _ => .none

private def parseFloatExpOpt (limit : Nat) : Option (List Char) → Option Int
  | none => some 0
  | some es => parseExpCapped limit es

private def clampFloatSig (sig : List Char) (e0 : Int) : List Char × Int :=
  if sig.length > 770 then
    (sig.take 770 ++ ['1'], e0 + Int.ofNat (sig.length - 771))
  else (sig, e0)

def parseFloatCanon (s : String) : Payload :=
  let (neg, rest) := splitSign s.toList
  let (mant, expOpt) := splitExp rest
  let (whole, fracOpt) := splitChar '.' mant
  if !validFloatMantissa whole fracOpt then .none
  else
    let frac := fracOpt.getD []
    match parseFloatExpOpt (s.length + 10000) expOpt with
    | none => .none
    | some expVal =>
      let combined := whole ++ frac
      let leadStripped := combined.dropWhile (· == '0')
      if leadStripped.isEmpty then .float 0
      else
        let revStripped := leadStripped.reverse.dropWhile (· == '0')
        let sig := revStripped.reverse
        let trailZeros := leadStripped.length - sig.length
        let e0 : Int := expVal - Int.ofNat frac.length + Int.ofNat trailZeros
        let order : Int := e0 + Int.ofNat (sig.length - 1)
        if order > 309 then .none
        else if order < -325 then .float 0
        else
          let (sig', e) := clampFloatSig sig e0
          let m := sig'.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
          let sm : Int := signedNat neg m
          if e ≥ 0 then floatOrNone (sm * 2^1074 * 10^e.toNat) 1
          else floatOrNone (sm * 2^1074) (10^(-e).toNat)

def parseBoolCanon (s : String) : Payload :=
  if s == "true" then .bool true
  else if s == "false" then .bool false
  else .none

private def isLeapYear (y : Nat) : Bool :=
  y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

private def monthDays (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

private def parseDateChars (cs : List Char) : Option Int :=
  match cs with
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] => do
    let y ← parseDigits [y1, y2, y3, y4]
    let m ← parseDigits [m1, m2]
    let d ← parseDigits [d1, d2]
    guard (1 ≤ y && y ≤ 9999 && 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ monthDays y m)
    let priorDays := ((List.range (m - 1)).map fun i => monthDays y (i + 1)).sum
    let days := yearStart y + Int.ofNat priorDays + Int.ofNat (d - 1)
    guard (-719162 ≤ days && days ≤ 2932896)
    return days
  | _ => none

def parseDateCanon (s : String) : Payload :=
  match parseDateChars s.toList with
  | some d => if -719162 ≤ d && d ≤ 2932896 then .date d else .none
  | none => .none

private def parseTimestampMicros (tail : List Char) : Option Nat :=
  match tail with
  | ['Z'] => some 0
  | '.' :: fracAndZ =>
    if fracAndZ.length < 2 || fracAndZ.getLast? != some 'Z' then none
    else
      let frac := fracAndZ.dropLast
      if frac.isEmpty || frac.length > 6 then none
      else match parseDigits frac with
        | some f => some (f * 10^(6 - frac.length))
        | none => none
  | _ => none

private def parseTimestampVal (cs : List Char) : Option Int :=
  if cs.length < 20 then none
  else
    match parseDateChars (cs.take 10), cs.drop 10 with
    | some day, 'T' :: h1 :: h2 :: ':' :: m1 :: m2 :: ':' :: s1 :: s2 :: tail =>
      match parseDigits [h1, h2], parseDigits [m1, m2], parseDigits [s1, s2], parseTimestampMicros tail with
      | some hh, some mm, some ss, some micros =>
        if hh > 23 || mm > 59 || ss > 59 then none
        else some (day * 86400000000 + Int.ofNat ((hh * 3600 + mm * 60 + ss) * 1000000 + micros))
      | _, _, _, _ => none
    | _, _ => none

def parseTimestampCanon (s : String) : Payload :=
  match parseTimestampVal s.toList with
  | some total => if -62135596800000000 ≤ total && total < 253402300800000000 then .timestamp total else .none
  | none => .none

end DanaCore
