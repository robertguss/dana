import Lean.Data.Json.Parser

namespace DanaCore

private inductive CalendarToken where
  | literal (c : Char)
  | field (c : Char)

private def calendarTokens (timestamp : Bool) : List Char → Option (List CalendarToken)
  | '%' :: '%' :: rest => (.literal '%' :: ·) <$> calendarTokens timestamp rest
  | '%' :: 'F' :: rest =>
    ([.field 'Y', .literal '-', .field 'm', .literal '-', .field 'd'] ++ ·) <$>
      calendarTokens timestamp rest
  | '%' :: 'T' :: rest =>
    if timestamp then
      ([.field 'H', .literal ':', .field 'M', .literal ':', .field 'S'] ++ ·) <$>
        calendarTokens timestamp rest
    else none
  | '%' :: ':' :: 'z' :: rest =>
    if timestamp then (.field ':' :: ·) <$> calendarTokens timestamp rest else none
  | '%' :: c :: rest =>
    if ['Y', 'm', 'd'].contains c || (timestamp && ['H', 'M', 'S', 'f', 'z'].contains c)
    then (.field c :: ·) <$> calendarTokens timestamp rest else none
  | ['%'] => none
  | c :: rest => (.literal c :: ·) <$> calendarTokens timestamp rest
  | [] => some []

private def takeCalendarDigits (len : Nat) (input : List Char) : Option (Int × List Char) := do
  let digits := input.take len
  if len == 0 || digits.length != len || !digits.all Char.isDigit then none
  else
    let n ← (String.ofList digits).toNat?
    some (Int.ofNat n, input.drop len)

private def readCalendarOffset (colon : Bool) : List Char → Option (Int × List Char)
  | 'Z' :: rest | 'z' :: rest => some (0, rest)
  | sign :: input => do
    if sign != '+' && sign != '-' then none else
      let (h, rest) ← takeCalendarDigits 2 input
      let rest ← match rest with
        | ':' :: tail => some tail
        | _ => if colon then none else some rest
      let (m, tail) ← takeCalendarDigits 2 rest
      if h > 23 || m > 59 then none
      else some ((if sign == '-' then -1 else 1) * (3600 * h + 60 * m), tail)
  | [] => none

private def readCalendarField (c : Char) (input : List Char) : Option (Int × List Char) :=
  match c with
  | 'Y' => takeCalendarDigits 4 input
  | 'f' => do
    let len := ((input.take 6).takeWhile Char.isDigit).length
    let (v, rest) ← takeCalendarDigits len input
    some (v * (10 : Int) ^ (6 - len), rest)
  | ':' | 'z' => readCalendarOffset (c == ':') input
  | _ => takeCalendarDigits 2 input

private def readCalendarTokens :
    List CalendarToken → List Char → List (Char × Int) → Option (List (Char × Int))
  | [], [], fields => some fields
  | .literal c :: tokens, d :: input, fields =>
    if c == d then readCalendarTokens tokens input fields else none
  | .field c :: tokens, input, fields => do
    let (v, rest) ← readCalendarField c input
    let key := if c == ':' then 'z' else c
    let old := fields.lookup key
    if old.isSome && old != some v then none
    else readCalendarTokens tokens rest ((key, v) :: fields)
  | _, _, _ => none

def parseCalendarFields (input fmt : String) (timestamp : Bool) :
    Option (Int × Nat × Nat × Int) := do
  let tokens ← calendarTokens timestamp fmt.toList
  let fields ← readCalendarTokens tokens input.toList []
  let y ← fields.lookup 'Y'
  let m ← fields.lookup 'm'
  let d ← fields.lookup 'd'
  let h := (fields.lookup 'H').getD 0
  let minute := (fields.lookup 'M').getD 0
  let s := (fields.lookup 'S').getD 0
  let f := (fields.lookup 'f').getD 0
  let z := (fields.lookup 'z').getD 0
  if h > 23 || minute > 59 || s > 59 then none
  else some (y, m.toNat, d.toNat, (3600 * h + 60 * minute + s - z) * 1000000 + f)

private def calendarDigits (width : Nat) (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

def formatCalendarFields (date : Int × Nat × Nat) (micros : Option Int) (fmt : String) :
    Option String := do
  let tokens ← calendarTokens micros.isSome fmt.toList
  let (y, m, d) := date
  let us := (micros.getD 0).toNat
  let seconds := us / 1000000
  some <| String.join <| tokens.map fun
    | .literal c => String.singleton c
    | .field 'Y' => (if y < 0 then "-" else "") ++ calendarDigits 4 y.natAbs
    | .field 'm' => calendarDigits 2 m
    | .field 'd' => calendarDigits 2 d
    | .field 'H' => calendarDigits 2 (seconds / 3600)
    | .field 'M' => calendarDigits 2 (seconds / 60 % 60)
    | .field 'S' => calendarDigits 2 (seconds % 60)
    | .field 'f' => calendarDigits 6 (us % 1000000)
    | .field 'z' => "+0000"
    | .field _ => "+00:00"

def textSplit (s sep : String) : List String :=
  if sep.isEmpty then "" :: s.toList.map String.singleton ++ [""] else s.splitOn sep

def textLines (s : String) : List String :=
  if s.isEmpty then [] else
    match (s.splitOn "\n").reverse with
    | [] => []
    | last :: rest =>
      let lines := rest.reverse.map fun line =>
        if line.endsWith "\r" then String.ofList (line.toList.dropLast) else line
      if last.isEmpty then lines else lines ++ [last]

def textIndexOf (s needle : String) : Option Nat :=
  let chars := needle.toList
  let size := chars.length
  let rec search : List Char → Nat → Option Nat
    | [], i => if size == 0 then some i else none
    | c :: rest, i =>
      if (c :: rest).take size == chars then some i else search rest (i + 1)
  search s.toList 0

def textPad (s fill : String) (width : Int) (left : Bool) : String :=
  let chars := fill.toList.toArray
  if chars.isEmpty then s else
    let pad := String.ofList <| (List.range (width.toNat - s.length)).map fun i =>
      chars[i % chars.size]!
    if left then pad ++ s else s ++ pad

inductive ScalarJson where
  | null
  | bool (value : Bool)
  | str (value : String)
  | number (raw : String)
  | array (values : List ScalarJson)
  | object (fields : List (String × ScalarJson))

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def jsonHex4 : Parser Nat := do
  let a ← Lean.Json.Parser.hexChar
  let b ← Lean.Json.Parser.hexChar
  let c ← Lean.Json.Parser.hexChar
  let d ← Lean.Json.Parser.hexChar
  pure (a.toNat * 4096 + b.toNat * 256 + c.toNat * 16 + d.toNat)

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def jsonStringChar : Parser Char := do
  let c ← peek!
  if c == '"' then fail "end of string"
  else if c == '\\' then
    skip
    if (← peek!) == 'u' then
      skip
      let a ← jsonHex4
      if 0xd800 ≤ a && a < 0xdc00 then
        skipString "\\u"
        let b ← jsonHex4
        if 0xdc00 ≤ b && b < 0xe000 then pure (Char.ofNat (0x10000 + (a - 0xd800) * 1024 + b - 0xdc00))
        else fail "invalid JSON surrogate pair"
      else if a ≥ 0xdc00 && a < 0xe000 then fail "unpaired JSON surrogate"
      else pure (Char.ofNat a)
    else Lean.Json.Parser.escapedChar
  else if c.toNat < 0x20 then fail "unescaped JSON control character"
  else any

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def jsonStringText : Parser String := do
  skipChar '"'
  let text ← manyChars jsonStringChar
  skipChar '"'
  pure text

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def parseJsonNumberText : Parser String := do
  let sign ← (pstring "-") <|> pure ""
  let whole ← (pstring "0") <|> many1Chars digit
  let frac ← (do let dot ← pstring "."; return dot ++ (← many1Chars digit)) <|> pure ""
  let expo ← (do
    let e ← pstring "e" <|> pstring "E"
    let sign ← (pstring "+" <|> pstring "-") <|> pure ""
    return e ++ sign ++ (← many1Chars digit)) <|> pure ""
  pure (sign ++ whole ++ frac ++ expo)

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def jsonItems (item : Parser α) (close : Char) : Parser (List α) := do
  if (← peek!) == close then pure [] else
    let first ← item
    let rest ← many (skipChar ',' *> ws *> item)
    pure (first :: rest.toList)

open Std.Internal.Parsec Std.Internal.Parsec.String in
private def parseScalarJson : Nat → Parser ScalarJson
  | 0 => fail "JSON nesting too deep"
  | fuel + 1 => do
    let c ← peek!
    if fuel == 0 && (c == '[' || c == '{') then fail "JSON nesting too deep"
    let value ← match c with
      | '[' => do
        skip; ws
        let items ← jsonItems (parseScalarJson fuel) ']'
        skipChar ']'
        pure (.array items)
      | '{' => do
        skip; ws
        let fields ← jsonItems (do
          let key ← jsonStringText
          ws; skipChar ':'; ws
          let value ← parseScalarJson fuel
          pure (key, value)) '}'
        skipChar '}'
        pure (.object fields)
      | '"' => ScalarJson.str <$> jsonStringText
      | 't' => skipString "true" *> pure (.bool true)
      | 'f' => skipString "false" *> pure (.bool false)
      | 'n' => skipString "null" *> pure .null
      | _ => ScalarJson.number <$> parseJsonNumberText
    ws
    pure value

private def jsonWhitespace (c : Char) : Bool :=
  c.toNat == 0x20 || (c.toNat >= 0x09 && c.toNat <= 0x0d) ||
    [0x85, 0xa0, 0x1680, 0x2028, 0x2029, 0x202f, 0x205f, 0x3000].contains c.toNat ||
    (c.toNat >= 0x2000 && c.toNat <= 0x200a)

private def trimJsonPath (cs : List Char) : List Char :=
  ((cs.dropWhile jsonWhitespace).reverse.dropWhile jsonWhitespace).reverse

private def jsonPathSteps (value : ScalarJson) (path : List Char) : Nat → Option ScalarJson
  | 0 => none
  | fuel + 1 => do
    let path := path.dropWhile (· == '.')
    match path with
    | [] => some value
    | '[' :: rest =>
      let index := trimJsonPath (rest.takeWhile (· != ']'))
      let tail ← match rest.dropWhile (· != ']') with
        | ']' :: tail => some tail
        | _ => none
      let index := match index with | '+' :: ds => ds | ds => ds
      let n ← (String.ofList index).toNat?
      match value with
      | .array items =>
        let item ← items[n]?
        jsonPathSteps item tail fuel
      | _ => none
    | path =>
      let isKey := fun c => c != '.' && c != '['
      let key := String.ofList (path.takeWhile isKey)
      match value with
      | .object fields =>
        let item ← fields.reverse.lookup key
        jsonPathSteps item (path.dropWhile isKey) fuel
      | _ => none

open Std.Internal.Parsec Std.Internal.Parsec.String in
def scalarJsonPath (json path : String) : Option ScalarJson := do
  let root ← (Parser.run (ws *> parseScalarJson 257 <* eof) json).toOption
  let path := trimJsonPath path.toList
  let path := match path with | '$' :: rest => rest | _ => path
  jsonPathSteps root path (path.length + 1)

private def escapeJsonChar (c : Char) : String :=
  match c with
  | '\x08' => "\\b" | '\x0c' => "\\f"
  | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
  | '"' => "\\\"" | '\\' => "\\\\"
  | c =>
    if c.toNat < 0x20 then
      let hex := "0123456789abcdef".toList.toArray
      "\\u00" ++ String.ofList [hex[c.toNat / 16]!, hex[c.toNat % 16]!]
    else String.singleton c

private def quoteJsonText (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapeJsonChar) ++ "\""

private def renderScalarJson : Nat → ScalarJson → String
  | 0, _ => ""
  | _ + 1, .null => "null"
  | _ + 1, .bool b => if b then "true" else "false"
  | _ + 1, .str s => quoteJsonText s
  | _ + 1, .number raw => raw
  | fuel + 1, .array items =>
    "[" ++ String.intercalate "," (items.map (renderScalarJson fuel)) ++ "]"
  | fuel + 1, .object fields =>
    "{" ++ String.intercalate "," (fields.map fun (k, v) =>
      quoteJsonText k ++ ":" ++ renderScalarJson fuel v) ++ "}"

def scalarJsonText (value : ScalarJson) : String :=
  match value with
  | .str s => s
  | _ => renderScalarJson 257 value

private def jsonNumberParts (raw : String) : Option (Bool × String × Int) := do
  let negative := raw.startsWith "-"
  let cs := if negative then raw.toList.drop 1 else raw.toList
  let isMantissa := fun c => c != 'e' && c != 'E'
  let mantissa := cs.takeWhile isMantissa
  let exponent ← match cs.dropWhile isMantissa with
    | [] => some 0
    | _ :: '+' :: ds | _ :: ds => (String.ofList ds).toInt?
  let whole := mantissa.takeWhile (· != '.')
  let frac := (mantissa.dropWhile (· != '.')).drop 1
  let digits := (whole ++ frac).dropWhile (· == '0')
  some (negative, String.ofList digits, exponent - Int.ofNat frac.length)

def jsonNumberInteger (scale : Int) (raw : String) : Option Int := do
  let (negative, digits, shift) ← jsonNumberParts raw
  if digits.isEmpty then some 0 else
    let shift := shift + scale
    let digits ← if shift < 0 then
        let kept := digits.length - shift.natAbs
        if kept == 0 || kept > 39 || !(digits.toList.drop kept).all (· == '0') then none
        else some (String.ofList (digits.toList.take kept))
      else if digits.length + shift.toNat > 39 then none
        else some (digits ++ String.ofList (List.replicate shift.toNat '0'))
    let n ← digits.toNat?
    some (if negative then -(Int.ofNat n) else Int.ofNat n)

def jsonNumberFloat (raw : String) : Option Float := do
  let (negative, digits, shift) ← jsonNumberParts raw
  let magnitude := Int.ofNat digits.length + shift
  if digits.isEmpty || magnitude < -324 then some (if negative then -0.0 else 0.0)
  else if magnitude > 309 then none
  else
    let n ← digits.toNat?
    let v : Float := OfScientific.ofScientific n (shift < 0) shift.natAbs
    if v.isInf then none else some (if negative then -v else v)

end DanaCore
