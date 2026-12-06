import DanaCore.Syntax

namespace DanaCore

def scale : Int := 10^18

def roundEven (a b : Int) : Int :=
  let q := a.natAbs / b.natAbs
  let twice := 2 * (a.natAbs % b.natAbs)
  let n := if twice > b.natAbs || (twice == b.natAbs && q % 2 == 1) then q+1 else q
  if (a < 0) != (b < 0) then -(Int.ofNat n) else Int.ofNat n

def intResult (n : Int) : Except Code Payload :=
  if -(2^63) ≤ n && n < 2^63 then .ok (.int n) else .error .arithmetic

def decimalResult (n : Int) : Except Code Payload :=
  if n.natAbs < 2^127 then .ok (.decimal n) else .error .arithmetic

def floatUnits (b : UInt64) : Int :=
  let x := b.toNat
  let e := x / 2^52 % 2048
  let m := x % 2^52
  let n := if e == 0 then m else (2^52+m)*2^(e-1)
  if x ≥ 2^63 then -(Int.ofNat n) else Int.ofNat n

def floatResult (a b : Int) : Except Code Payload :=
  if b == 0 then .error .arithmetic else
  let shift := (a.natAbs / b.natAbs).log2 - 52
  let m := (roundEven a (b * 2^shift)).natAbs
  let bits := shift * 2^52 + m
  if bits ≥ 2047 * 2^52 then .error .arithmetic else
  let sign := if bits != 0 && (a < 0) != (b < 0) then 2^63 else 0
  .ok (.float (UInt64.ofNat (sign + bits)))

def arithmetic (op : Binary) (a b : Payload) : Except Code Payload := do
  match a,b with
  | .int x,.int y =>
    match op with
    | .add => intResult (x+y)
    | .sub => intResult (x-y)
    | .mul => intResult (x*y)
    | .div => if y == 0 then throw .arithmetic else intResult (x.tdiv y)
    | _ => throw .invalid
  | .decimal x,.decimal y =>
    match op with
    | .add => decimalResult (x+y)
    | .sub => decimalResult (x-y)
    | .mul => decimalResult (roundEven (x*y) scale)
    | .div => if y == 0 then throw .arithmetic else decimalResult (roundEven (x*scale) y)
    | _ => throw .invalid
  | .float u,.float v =>
    let x := floatUnits u
    let y := floatUnits v
    match op with
    | .add => floatResult (x+y) 1
    | .sub => floatResult (x-y) 1
    | .mul => floatResult (x*y) (2^1074)
    | .div => floatResult (x*2^1074) y
    | _ => throw .invalid
  | _,_ => throw .invalid

def yearStart (y : Nat) : Int :=
  let n := y-1
  Int.ofNat (365*n+n/4-n/100+n/400) - 719162

def calendarYear (day : Int) : Nat → Nat → Nat → Nat
  | 0,lo,_ => lo
  | k+1,lo,hi =>
    let mid := (lo+hi)/2
    if yearStart mid ≤ day then calendarYear day k mid hi else calendarYear day k lo mid

def calendarMonth : List Nat → Nat → Nat → Nat × Nat
  | [],m,d => (m,d)
  | len::rest,m,d => if d ≤ len then (m,d) else calendarMonth rest (m+1) (d-len)

def calendar (day : Int) : Nat × Nat × Nat :=
  let lo := calendarYear day 14 1 10000
  let d := (day-yearStart lo+1).toNat
  let feb := (yearStart (lo+1)-yearStart lo-337).toNat
  let (m,r) := calendarMonth [31,feb,31,30,31,30,31,31,30,31,30] 1 d
  (lo,m,r)

def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width-s.length) '0') ++ s

def fraction (width n : Nat) : String :=
  if n == 0 then "" else "." ++ ((pad width n).dropEndWhile (· == '0')).toString

def showDate (d : Int) : String :=
  let (y,m,day) := calendar d
  pad 4 y ++ "-" ++ pad 2 m ++ "-" ++ pad 2 day

def showFloat (bits : UInt64) : String := Id.run do
  let x := (floatUnits bits).natAbs
  if x == 0 then return "0f"
  let sign := if bits.toNat ≥ 2^63 then "-" else ""
  let denom : Nat := 2^1074
  let magnitude := (toString (x * 10^324 / denom)).length
  for digits in [1:18] do
    let places := 324 + digits - magnitude
    let zeros := magnitude - (324 + digits)
    let d : Nat := 10^places
    let factor : Nat := 10^zeros
    let nearest := roundEven (x*d) (denom*factor)
    for candidate in [nearest,nearest+1,nearest-1] do
      let n : Nat := candidate.natAbs * factor
      if let .ok (.float b) := floatResult (n*denom) d then
        if (floatUnits b).natAbs == x then
          return sign ++ toString (n/d) ++ fraction places (n%d) ++ "f"
  return sign ++ toString (x/denom) ++ fraction 1074 ((x%denom)*5^1074) ++ "f"

end DanaCore
