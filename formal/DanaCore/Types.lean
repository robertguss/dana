import DanaCore.Wire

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

def httpsKeys (c : Context) (a : Adapter) (l : Label) : Except Code (List String) := do
  let .https h p cred _ allows := a | throw .invalid
  let grants := c.grants.filterMap fun
    | .allowHttps x y z keys tags => if x == h && y == p && z == cred then some (keys,tags) else none
    | _ => none
  let [(keys,tags)] := grants | throw (if grants.isEmpty then .denied else .invalid)
  unless l.within tags && l.within allows do throw .denied
  return keys

def introIndex (p : Program) (i : Nat) (arm : Arm) : Option Nat :=
  p.plans.findIdx? fun q => q.op == .read i arm

def numeric (b : Base) := [Base.int,.decimal,.float].contains b

def unaryType (op : Unary) (t : ScalarTy) : Option ScalarTy :=
  match op,t.base with
  | .neg,.int | .neg,.decimal | .neg,.float | .not,.bool
  | .trim,.text | .lower,.text | .validateToken,.text | .coarsen,.date => some t
  | .empty,.text => some ⟨.bool,t.nullable⟩
  | .toDecimal,.int => some ⟨.decimal,t.nullable⟩
  | _,_ => none

def binaryType (op : Binary) (a b : ScalarTy) : Option ScalarTy :=
  if a.base != b.base then none else
  let nullable := a.nullable || b.nullable
  match op with
  | .add | .sub | .mul | .div => if numeric a.base then some ⟨a.base,nullable⟩ else none
  | .eq | .ne => some ⟨.bool,false⟩
  | .lt | .le | .gt | .ge => some ⟨.bool,nullable⟩
  | .contains => if a.base == .text then some ⟨.bool,nullable⟩ else none
  | .and | .or => if a.base == .bool && !nullable then some a else none
  | .default => if a.nullable then some b else none

def Expr.ty : Expr → ScalarTy | .e t .. => t
def Expr.label : Expr → Label | .e _ l .. => l
def Expr.failure : Expr → Label | .e _ _ f .. => f
def Expr.grain : Expr → ColGrain | .e _ _ _ g _ => g
def Expr.literal : Expr → Bool | .e _ _ _ _ (.lit _) => true | _ => false

def exprUnvalidatedFail (e : Expr) : Bool × Trust :=
  match e with
  | .e ty _ _ _ term =>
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
      match op with
      | .neg => if ty.base == .int then (true,maxTrust tx x.label.trust) else (cx,tx)
      | _ => (cx,tx)
    | .bin op x y =>
      let (cx,tx) := exprUnvalidatedFail x
      let (cy,ty') := exprUnvalidatedFail y
      if [Binary.add,.sub,.mul,.div].contains op then
        (true,maxTrust tx (maxTrust ty' (maxTrust x.label.trust y.label.trust)))
      else if [Binary.and,.or,.default].contains op then
        (cx || cy,maxTrust tx (maxTrust ty' (if cy then x.label.trust else .trusted)))
      else (cx || cy,maxTrust tx ty')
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
  | .interpolate .. => some ⟨.text,false⟩
  | .bucket x w => if x.ty.base == .int && w > 0 then some x.ty else none
  | .round x n => if x.ty.base == .decimal && n ≤ 18 then some x.ty else none

def operandRisk : List Expr → Risk
  | [] => .current
  | e :: rest =>
    if e.grain.origins.any (fun o => rest.any fun x => x.grain.origins.any (·.plan == o.plan)) then
      .nonAdditive
    else worst e.grain.risk (operandRisk rest)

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
  | .un .validateToken x => return (if t.nullable then l else ⟨l.tags,x.failure.trust⟩,f.join l,g)
  | .un .neg _ => return (l,if t.base == .int then f.join l else f,g)
  | .bucket .. | .round .. => return (l,f.join l,g)
  | .bin op x y =>
    let nonlinear := (op == .div && !y.literal) || (op == .mul && !x.literal && !y.literal)
    let fail := if [Binary.add,.sub,.mul,.div].contains op then f.join l else f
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
      | .if c a b => [c,a,b]
      | .un _ x | .bucket x _ | .round x _ => [x]
      | .bin _ x y => [x,y]
      | .interpolate _ parts => parts.map Prod.fst
    termType fields term == some ty && annotations fields ty term children == (l,f,g) &&
      match term with
      | .lit v => decide (conforms v.ty v.payload)
      | .field _ => true
      | .if c a b => validExpr fields c && validExpr fields a && validExpr fields b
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
