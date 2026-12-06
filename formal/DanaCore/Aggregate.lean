import DanaCore.Types
import DanaCore.Scalar

namespace DanaCore

def Agg.arg : Agg → Option Expr
  | .count => none
  | .countDistinct e | .countIf e | .sum e | .min e | .max e | .mean e
  | .variance e | .stddev e | .median e | .percentile e _ => some e

def Agg.checkedType (a : Agg) (t : TableTy) : Except Code ScalarTy := do
  let some e := a.arg | return ⟨.int,false⟩
  require (validExpr t.fields e)
  match a with
  | .min _ | .max _ => return ⟨e.ty.base,true⟩
  | .countDistinct _ => return ⟨.int,false⟩
  | _ => require (e.grain.risk == .current)
  if let .countIf _ := a then
    require (e.ty.base == .bool)
    return ⟨.int,false⟩
  if let .percentile _ p := a then require (0 ≤ p && p ≤ scale)
  require (numeric e.ty.base)
  if let .sum _ := a then return ⟨e.ty.base,false⟩
  return ⟨if e.ty.base == .float then .float else .decimal,true⟩

def units : Payload → Except Code Int
  | .int i => .ok (i*scale)
  | .decimal n => .ok n
  | .float b => .ok (floatUnits b)
  | _ => .error .invalid

def roundRoot (a b : Nat) : Nat :=
  let n := Nat.sqrt (a/b)
  let midpoint := b*(2*n+1)^2
  if 4*a > midpoint || (4*a == midpoint && n%2 == 1) then n+1 else n

def finishRatio (base : Base) (root : Bool) (a b : Int) : Except Code Payload := do
  require (b > 0)
  match base with
  | .int => intResult (a.tdiv scale)
  | .decimal => decimalResult (if root then Int.ofNat (roundRoot a.toNat b.toNat) else roundEven a b)
  | .float =>
    if !root then return ← floatResult a b
    let shift := (Nat.sqrt (a.toNat/b.toNat)).log2 - 52
    let m := roundRoot a.toNat (b.toNat*2^(2*shift))
    floatResult (m*2^shift) 1
  | _ => throw .invalid

def reduce (a : Agg) (base : Base) (values : List Payload) : Except Code Payload := do
  if let .count := a then return ← intResult values.length
  let xs := values.filter (· != .none)
  let n : Int := xs.length
  match a with
  | .countDistinct _ => return ← intResult xs.eraseDups.length
  | .countIf _ => return ← intResult (xs.filter (· == .bool true)).length
  | .sum _ => pure ()
  | _ => if xs.isEmpty then return .none
  let sorted := xs.mergeSort fun x y => payloadOrder x y != .gt
  match a with
  | .min _ => return sorted.headD .none
  | .max _ => return sorted.getLast?.getD .none
  | .median _ | .percentile .. =>
    let p := match a with | .percentile _ p => p | _ => scale/2
    let k := (n-1)*p
    let j := (k/scale).toNat
    let r := k%scale
    let x ← units (sorted[j]?.getD .none)
    let y ← units (sorted[j+(if r == 0 then 0 else 1)]?.getD .none)
    finishRatio base false (x*(scale-r)+y*r) scale
  | _ =>
    let ns ← xs.mapM units
    let total := ns.sum
    if let .sum _ := a then return ← finishRatio base false total 1
    if let .mean _ := a then return ← finishRatio base false total n
    if n < 2 then return .none
    let num := n*(ns.map (fun x => x*x)).sum-total*total
    let root := match a with | .stddev _ => true | _ => false
    let factor := if root then 1 else if base == .float then 2^1074 else scale
    finishRatio base root num (n*(n-1)*factor)

end DanaCore
