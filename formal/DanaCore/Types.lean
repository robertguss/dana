import DanaCore.Wire
import DanaCore.Pattern

namespace DanaCore

def bottom : Label := ⟨[],.trusted⟩

def Label.join (a b : Label) : Label :=
  ⟨(a.tags ++ b.tags).eraseDups.mergeSort,
    if a.trust == .trusted && b.trust == .trusted then .trusted else .untrusted⟩

def Label.within (a : Label) (ts : TagSet) := a.tags.all ts.contains

def identifier (s : String) : Bool :=
  !s.isEmpty && !s.front.isDigit && s.toList.all (fun c => c.isAlphanum || c == '_')

def unicodeSpace (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace || [11,12,133,160,5760,8232,8233,8239,8287,12288].contains n ||
    (8192 ≤ n && n ≤ 8202)

def maxTrust (a b : Trust) : Trust :=
  if a == .trusted && b == .trusted then .trusted else .untrusted

def require (b : Bool) : Except Code Unit := if b then .ok () else .error .invalid

def introIndex (p : Program) (i : Nat) (arm : Arm) : Option Nat :=
  p.plans.findIdx? fun q => q.op == .read i arm

def numeric (b : Base) := [Base.int,.decimal,.float].contains b

def isValidation : Unary → Bool
  | .validateToken | .validatePattern _ => true
  | _ => false

def isTryParse : Unary → Bool
  | .tryParseInt | .tryParseDecimal | .tryParseFloat
  | .tryParseBool | .tryParseDate | .tryParseTimestamp => true
  | _ => false

def unaryArithFallible (op : Unary) (b : Base) : Bool :=
  match op,b with
  | .neg,.int | .neg,.duration | .abs,.int
  | .floor,.decimal | .ceil,.decimal
  | .toInt,.decimal | .toInt,.float => true
  | _,_ => false

def binaryArithFallible (op : Binary) : Bool :=
  [Binary.add,.sub,.mul,.div,.mod].contains op

def unaryType (op : Unary) (t : ScalarTy) : Option ScalarTy :=
  match op,t.base with
  | .neg,.int | .neg,.decimal | .neg,.float | .neg,.duration
  | .abs,.int | .abs,.decimal | .abs,.float
  | .floor,.decimal | .floor,.float | .ceil,.decimal | .ceil,.float
  | .not,.bool | .trim,.text | .lower,.text | .upper,.text
  | .validateToken,.text | .coarsen,.date => some t
  | .validatePattern pat,.text => if validPattern pat then some t else none
  | .empty,.text => some ⟨.bool,t.nullable⟩
  | .len,.text | .year,.date | .year,.timestamp | .month,.date | .month,.timestamp
  | .day,.date | .day,.timestamp | .dow,.date | .dow,.timestamp
  | .hour,.timestamp => some ⟨.int,t.nullable⟩
  | .toDate,.timestamp => some ⟨.date,t.nullable⟩
  | .toDecimal,.int => some ⟨.decimal,t.nullable⟩
  | .toInt,.decimal | .toInt,.float => some ⟨.int,t.nullable⟩
  | .toFloat,.int | .toFloat,.decimal => some ⟨.float,t.nullable⟩
  | .tryParseInt,.text => some ⟨.int,true⟩
  | .tryParseDecimal,.text => some ⟨.decimal,true⟩
  | .tryParseFloat,.text => some ⟨.float,true⟩
  | .tryParseBool,.text => some ⟨.bool,true⟩
  | .tryParseDate,.text => some ⟨.date,true⟩
  | .tryParseTimestamp,.text => some ⟨.timestamp,true⟩
  | _,_ => none

def binaryType (op : Binary) (a b : ScalarTy) : Option ScalarTy :=
  let nullable := a.nullable || b.nullable
  match op,a.base,b.base with
  | .add,.date,.int | .sub,.date,.int => some ⟨.date,nullable⟩
  | .sub,.date,.date => some ⟨.int,nullable⟩
  | .add,.timestamp,.duration | .sub,.timestamp,.duration => some ⟨.timestamp,nullable⟩
  | .sub,.timestamp,.timestamp | .add,.duration,.duration | .sub,.duration,.duration =>
      some ⟨.duration,nullable⟩
  | .add,x,y | .sub,x,y | .mul,x,y | .div,x,y =>
      if x == y && numeric x then some ⟨x,nullable⟩ else none
  | .mod,.int,.int => some ⟨.int,nullable⟩
  | .mod,.decimal,.decimal => some ⟨.decimal,nullable⟩
  | .eq,x,y | .ne,x,y => if x == y then some ⟨.bool,false⟩ else none
  | .lt,x,y | .le,x,y | .gt,x,y | .ge,x,y => if x == y then some ⟨.bool,nullable⟩ else none
  | .contains,.text,.text | .startsWith,.text,.text | .endsWith,.text,.text =>
      some ⟨.bool,nullable⟩
  | .and,.bool,.bool | .or,.bool,.bool => if !nullable then some a else none
  | .default,x,y => if x == y && a.nullable then some b else none
  | _,_,_ => none

def ternaryType (op : Ternary) (a b c : ScalarTy) : Option ScalarTy :=
  let nullable := a.nullable || b.nullable || c.nullable
  match op,a.base,b.base,c.base with
  | .replace,.text,.text,.text | .slice,.text,.int,.int => some ⟨.text,nullable⟩
  | .split,.text,.text,.int => some ⟨.text,true⟩
  | _,_,_,_ => none

def Expr.ty : Expr → ScalarTy | .e t .. => t
def Expr.label : Expr → Label | .e _ l .. => l
def Expr.failure : Expr → Label | .e _ _ f .. => f
def Expr.grain : Expr → ColGrain | .e _ _ _ g _ => g
def Expr.literal : Expr → Bool | .e _ _ _ _ (.lit _) => true | _ => false

def exprUnvalidatedFail (e : Expr) : Bool × Trust :=
  match e with
  | .e _ _ _ _ term =>
    match term with
    | .lit _ | .field _ => (false,.trusted)
    | .if c a b =>
      let (cc,tc) := exprUnvalidatedFail c
      let (ca,ta) := exprUnvalidatedFail a
      let (cb,tb) := exprUnvalidatedFail b
      let may := ca || cb
      (cc || may, maxTrust tc (maxTrust ta (maxTrust tb (if may then c.label.trust else .trusted))))
    | .un op x =>
      let (cx,tx) := exprUnvalidatedFail x
      if unaryArithFallible op x.ty.base then (true,maxTrust tx x.label.trust) else (cx,tx)
    | .bin op x y =>
      let (cx,tx) := exprUnvalidatedFail x
      let (cy,ty') := exprUnvalidatedFail y
      if binaryArithFallible op then
        (true,maxTrust tx (maxTrust ty' (maxTrust x.label.trust y.label.trust)))
      else if [Binary.and,.or,.default].contains op then
        (cx || cy,maxTrust tx (maxTrust ty' (if cy then x.label.trust else .trusted)))
      else (cx || cy,maxTrust tx ty')
    | .ter _ a b c =>
      let (ca,ta) := exprUnvalidatedFail a
      let (cb,tb) := exprUnvalidatedFail b
      let (cc,tc) := exprUnvalidatedFail c
      (ca || cb || cc,maxTrust ta (maxTrust tb tc))
    | .bucket x _ | .round x _ =>
      let (_,tx) := exprUnvalidatedFail x
      (true,maxTrust tx x.label.trust)
    | .interpolate _ parts =>
      parts.attach.foldl (fun (accC,accT) pair =>
        let (c,tr) := exprUnvalidatedFail pair.val.1
        (accC || c,maxTrust accT tr)) (false,.trusted)
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  have h := List.sizeOf_lt_of_mem pair.property
  cases pair with
  | mk p _ => cases p; simp_all; omega

def worst : Risk → Risk → Risk
  | .nonAdditive,_ | _,.nonAdditive => .nonAdditive
  | .fannedOut,_ | _,.fannedOut => .fannedOut
  | _,_ => .current

def termType (fields : List Field) : Term → Option ScalarTy
  | .lit v => some v.ty
  | .field n => (fields.find? (·.name == n)).map Field.ty
  | .if c a b => if c.ty == ⟨.bool,false⟩ && a.ty.base == b.ty.base then
      some ⟨a.ty.base,a.ty.nullable || b.ty.nullable⟩ else none
  | .un op x => unaryType op x.ty
  | .bin op x y => binaryType op x.ty y.ty
  | .ter op a b c => ternaryType op a.ty b.ty c.ty
  | .interpolate .. => some ⟨.text,false⟩
  | .bucket x w => if x.ty.base == .int && w > 0 then some x.ty else none
  | .round x n => if x.ty.base == .decimal && n ≤ 18 then some x.ty else none

def coherentOrigins (os : List Origin) : Bool :=
  !os.any fun o1 => os.any fun o2 => o1.plan == o2.plan && o1.stream != o2.stream

def operandRisk (es : List Expr) : Risk :=
  let origins := es.flatMap (·.grain.origins)
  if !coherentOrigins origins then .nonAdditive
  else es.foldl (fun r e => worst r e.grain.risk) .current

def annotations (fields : List Field) (t : ScalarTy) (term : Term) (children : List Expr) :
    Label × Label × ColGrain := Id.run do
  if let .field n := term then
    if let some f := fields.find? (·.name == n) then return (f.label,bottom,f.grain)
  let l := children.foldl (fun a x => a.join x.label) bottom
  let f := children.foldl (fun a x => a.join x.failure) bottom
  let risk := operandRisk children
  let origins := (children.flatMap (·.grain.origins)).eraseDups.mergeSort (fun a b => encode a ≤ encode b)
  let g := ColGrain.mk risk origins
  match term with
  | .if c .. | .bin .and c _ | .bin .or c _ | .bin .default c _ => return (l,f.join c.label,g)
  | .un op x =>
    let outL := if (isValidation op && !t.nullable) || (isTryParse op && !x.ty.nullable) then ⟨l.tags,x.failure.trust⟩ else l
    let outF := if isValidation op || unaryArithFallible op x.ty.base then f.join l else f
    return (outL,outF,g)
  | .bucket .. | .round .. => return (l,f.join l,g)
  | .bin op _ y =>
    let nonlinear := op == .div && !y.literal
    let fail := if binaryArithFallible op then f.join l else f
    return (l,fail,if nonlinear then {g with risk := .nonAdditive} else g)
  | _ => return (l,f,g)

def conforms (t : ScalarTy) : Payload → Prop
  | .none => t.nullable = true
  | .int n => t.base = .int ∧ -(2^63) ≤ n ∧ n < 2^63
  | .decimal n => t.base = .decimal ∧ n.natAbs < 2^127
  | .float b => t.base = .float ∧ b.toNat / 2^52 % 2048 < 2047 ∧ b.toNat ≠ 2^63
  | .bool _ => t.base = .bool
  | .text _ => t.base = .text
  | .bytes _ => t.base = .bytes
  | .date n => t.base = .date ∧ -719162 ≤ n ∧ n ≤ 2932896
  | .timestamp n => t.base = .timestamp ∧ -62135596800000000 ≤ n ∧ n < 253402300800000000
  | .duration n => t.base = .duration ∧ -(2^63) ≤ n ∧ n < 2^63

instance (t : ScalarTy) (v : Payload) : Decidable (conforms t v) := by
  cases v <;> unfold conforms <;> infer_instance

def validExpr (fields : List Field) (e : Expr) : Bool :=
  match e with
  | .e ty l f g term =>
    let children := match term with
      | .lit _ | .field _ => []
      | .if c a b | .ter _ c a b => [c,a,b]
      | .un _ x | .bucket x _ | .round x _ => [x]
      | .bin _ x y => [x,y]
      | .interpolate _ parts => parts.map Prod.fst
    termType fields term == some ty && annotations fields ty term children == (l,f,g) &&
      match term with
      | .lit v => decide (conforms v.ty v.payload)
      | .field _ => true
      | .if c a b | .ter _ c a b => validExpr fields c && validExpr fields a && validExpr fields b
      | .un _ x | .bucket x _ | .round x _ => validExpr fields x
      | .bin _ x y => validExpr fields x && validExpr fields y
      | .interpolate _ parts => parts.attach.all fun pair => validExpr fields pair.val.1
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  have h := List.sizeOf_lt_of_mem pair.property
  cases pair with
  | mk p _ => cases p; simp_all; omega

end DanaCore
