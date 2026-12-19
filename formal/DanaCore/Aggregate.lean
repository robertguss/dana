import DanaCore.Types
import DanaCore.Scalar

namespace DanaCore

def Agg.arg : Agg → Option Expr
  | .count => none
  | .countDistinct e | .countIf e | .sum e | .min e | .max e | .mean e
  | .variance e | .stddev e | .median e | .percentile e _ => some e

def Agg.measureArg : Agg → Option Expr
  | .count | .countIf _ => none
  | a => a.arg

def statisticBase (b : Base) := if b == .float then Base.float else Base.decimal

def Agg.output : Agg → ScalarTy
  | .count | .countDistinct _ | .countIf _ => ⟨.int,false⟩
  | .min e | .max e => ⟨e.ty.base,true⟩
  | .sum e => ⟨e.ty.base,false⟩
  | .mean e | .variance e | .stddev e | .median e | .percentile e _ => ⟨statisticBase e.ty.base,true⟩

def Agg.allowed : Agg → Bool
  | .count | .countDistinct _ | .min _ | .max _ => true
  | .countIf e => e.ty.base == .bool
  | .percentile e p => e.grain.risk == .current && numeric e.ty.base && 0 ≤ p && p ≤ scale
  | .sum e | .mean e | .variance e | .stddev e | .median e =>
    e.grain.risk == .current && numeric e.ty.base

def Agg.checkedType (a : Agg) (t : TableTy) : Except Code ScalarTy :=
  if a.allowed && a.arg.all (validExpr t.fields) then .ok a.output else .error .invalid

def units : Payload → Except Code Int
  | .int i => .ok (i*scale)
  | .decimal n => .ok n
  | .float b => .ok (floatUnits b)
  | _ => .error .invalid

def roundRoot (a b : Nat) : Nat :=
  let n := Nat.sqrt (a/b)
  let midpoint := b*(2*n+1)^2
  if 4*a > midpoint || (4*a == midpoint && n%2 == 1) then n+1 else n

def finishRatio (base : Base) (root : Bool) (a b : Int) : Except Code Payload :=
  if b ≤ 0 then .error .invalid else match base with
  | .int => intResult (a.tdiv scale)
  | .decimal => decimalResult (if root then Int.ofNat (roundRoot a.toNat b.toNat) else roundEven a b)
  | .float =>
    if !root then floatResult a b else
    let shift := (Nat.sqrt (a.toNat/b.toNat)).log2 - 52
    let m := roundRoot a.toNat (b.toNat*2^(2*shift))
    floatResult (m*2^shift) 1
  | _ => .error .invalid

def quantile (base : Base) (p : Int) (sorted : List Payload) : Except Code Payload := do
  let k := ((sorted.length : Int)-1)*p
  let j := (k/scale).toNat
  let r := k%scale
  let x ← units (sorted[j]?.getD .none)
  let y ← units (sorted[j+(if r == 0 then 0 else 1)]?.getD .none)
  finishRatio base false (x*(scale-r)+y*r) scale

def dispersion (base : Base) (root : Bool) (ns : List Int) : Except Code Payload :=
  let n : Int := ns.length
  if n < 2 then .ok .none else
    let num := n*(ns.map (fun x => x*x)).sum-ns.sum*ns.sum
    let factor := if root then 1 else if base == .float then 2^1074 else scale
    finishRatio base root num (n*(n-1)*factor)

def sortedValues (xs : List Payload) := xs.mergeSort fun x y => payloadOrder x y != .gt

def reduce (a : Agg) (base : Base) (values : List Payload) : Except Code Payload :=
  let xs := values.filter (· != .none)
  match a with
  | .count => intResult values.length
  | .countDistinct _ => intResult xs.eraseDups.length
  | .countIf _ => intResult (xs.filter (· == .bool true)).length
  | .sum _ => xs.mapM units >>= fun ns => finishRatio base false ns.sum 1
  | .min _ => .ok ((sortedValues xs).headD .none)
  | .max _ => .ok ((sortedValues xs).getLast?.getD .none)
  | .median _ => if xs.isEmpty then .ok .none else quantile base (scale/2) (sortedValues xs)
  | .percentile _ p => if xs.isEmpty then .ok .none else quantile base p (sortedValues xs)
  | .mean _ => if xs.isEmpty then .ok .none else
      xs.mapM units >>= fun ns => finishRatio base false ns.sum xs.length
  | .variance _ => xs.mapM units >>= dispersion base false
  | .stddev _ => xs.mapM units >>= dispersion base true

end DanaCore
