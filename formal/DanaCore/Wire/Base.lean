import DanaCore.Syntax

namespace DanaCore

inductive Sx where
  | atom (s : String)
  | str (s : String)
  | seq (xs : List Sx)
  deriving Inhabited, Repr

def digit (n : Nat) := Char.ofNat (if n < 10 then 48+n else 87+n)
def byteHex (n : Nat) := String.ofList [digit (n/16),digit (n%16)]
def escape (c : Char) : String :=
  if c == '"' || c == '\\' then String.ofList ['\\',c]
  else if c.toNat < 32 || c.toNat == 127 then "\\u00" ++ byteHex c.toNat
  else String.singleton c

def Sx.render : Sx → String
  | .atom s => s
  | .str s => "\"" ++ String.join (s.toList.map escape) ++ "\""
  | .seq xs => "(" ++ String.intercalate " " (xs.map Sx.render) ++ ")"

def nibble (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat-48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat-87)
  else none

def unhex : List Char → Option (List UInt8)
  | [] => some []
  | a::b::cs => do return UInt8.ofNat ((← nibble a)*16 + (← nibble b)) :: (← unhex cs)
  | _ => none

def quoted : List Char → String → Option (String × List Char)
  | [], _ => none
  | '"'::cs, s => some (s,cs)
  | '\\'::'u'::'0'::'0'::a::b::cs, s => do
    quoted cs (s.push (Char.ofNat ((← nibble a)*16 + (← nibble b))))
  | '\\'::c::cs, s => quoted cs (s.push c)
  | c::cs, s => quoted cs (s.push c)

partial def parseLoop : List Char → List Sx → List (List Sx) → Option Sx
  | [], [x], [] => some x
  | ' '::cs, xs, stack => parseLoop cs xs stack
  | '('::cs, xs, stack => parseLoop cs [] (xs::stack)
  | ')'::cs, xs, parent::stack => parseLoop cs (.seq xs.reverse :: parent) stack
  | '"'::cs, xs, stack => do
    let (s,rest) ← quoted cs ""
    parseLoop rest (.str s::xs) stack
  | c::cs, xs, stack => do
    guard (c != ')')
    let (tail,rest) := cs.span (fun x => x != ' ' && x != '(' && x != ')' && x != '"')
    parseLoop rest (.atom (String.ofList (c::tail))::xs) stack
  | _, _, _ => none

class Wire (α : Type) where
  put : α → Sx
  get : Sx → Option α

export Wire (put get)

def encode [Wire α] (x : α) := (put x).render ++ "\n"
def decode [Wire α] (s : String) : Option α := do
  guard (s.endsWith "\n")
  let x : α ← get (← parseLoop (s.dropEnd 1).toString.toList [] [])
  guard (encode x == s)
  return x

instance : Wire String := ⟨.str, fun | .str s => some s | _ => none⟩
instance : Wire Nat := ⟨fun n => .atom (toString n), fun
  | .atom s => do
    let n ← s.toNat?
    guard (n < 2^64)
    return n
  | _ => none⟩
instance : Wire Int := ⟨fun n => .atom (toString n), fun | .atom s => s.toInt? | _ => none⟩
instance : Wire Bool := ⟨fun b => .atom (toString b), fun
  | .atom "true" => some true | .atom "false" => some false | _ => none⟩
instance [Wire α] : Wire (List α) := ⟨fun xs => .seq (xs.map put), fun
  | .seq xs => xs.mapM get | _ => none⟩
instance [Wire α] : Wire (Option α) := ⟨fun x => .seq (x.toList.map put), fun
  | .seq [] => some none | .seq [x] => some <$> get x | _ => none⟩
instance [Wire α] [Wire β] : Wire (α × β) := ⟨fun p => .seq [put p.1,put p.2], fun
  | .seq [x,y] => do return (← get x, ← get y)
  | _ => none⟩
instance (priority := high) [Wire α] [Wire β] [Wire γ] : Wire (α × β × γ) :=
  ⟨fun p => .seq [put p.1,put p.2.1,put p.2.2], fun
  | .seq [x,y,z] => do return (← get x, ← get y, ← get z)
  | _ => none⟩

def bytesHex (xs : Array UInt8) := String.join (xs.toList.map fun b => byteHex b.toNat)
instance : Wire Digest := ⟨fun xs => .str (bytesHex xs), fun
  | .str s => do
    let xs ← unhex s.toList
    guard (xs.length == 32)
    return xs.toArray
  | _ => none⟩

def ordered (xs : List Sx) : Sx :=
  .seq ((xs.mergeSort fun a b => a.render ≤ b.render).eraseDupsBy fun a b => a.render == b.render)

def putSet [Wire α] (xs : List α) := ordered (xs.map put)

end DanaCore
