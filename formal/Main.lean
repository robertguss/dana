import DanaCore
open DanaCore

def failure (e : Code) := encode (Result.error e bottom)

def run (cmd s : String) : String := Id.run do
  match cmd with
  | "fmt" =>
    if let some r := decode (α := Request) s then return encode r
    if let some p := decode (α := Program) s then return encode p
    if let some v := decode (α := Result) s then return encode v
  | "check" =>
    let checked := match decode (α := Request) s with
      | some r => check r.program (some r.context)
      | none => match decode (α := Program) s with
        | some p => check p none
        | none => .error .invalid
    return match checked with | .ok _ => "ok\n" | .error e => failure e
  | "eval" =>
    if let some r := decode (α := Request) s then return encode (eval r).2
  | _ => pure ()
  return failure .invalid

def main (args : List String) : IO UInt32 := do
  let result ← try
    match args with
    | [cmd,path] => do
      let some s := String.fromUTF8? (← IO.FS.readBinFile path) | pure (failure .invalid)
      pure (run cmd s)
    | _ => pure (failure .invalid)
  catch _ => pure (failure .invalid)
  IO.print result
  return if result.startsWith "(error " then 1 else 0
