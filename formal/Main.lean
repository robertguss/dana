import DanaCore
open DanaCore

def failure (e : Code) := encode (Result.error e bottom)

def parseClearance (raw : String) : TagSet :=
  if raw.isEmpty then [] else (raw.splitOn ",").filter (fun s => !s.isEmpty)

def checkWitnessPairs : Nat → List String → Bool
  | _, [] => true
  | idx, input :: expected :: rest =>
    match decode (α := Request) (input ++ "\n") with
    | some r => encode (eval r) == expected ++ "\n" && checkWitnessPairs (idx + 1) rest
    | none => false
  | _, [_] => false

def runWitnesses (s : String) : String :=
  let lines := (s.splitOn "\n").filter (fun l => !l.isEmpty)
  if !lines.isEmpty && checkWitnessPairs 0 lines then "ok\n" else failure .invalid

def run (cmd s : String) (clearance : TagSet) (det : Bool) : String := Id.run do
  match cmd with
  | "fmt" =>
    if det || !clearance.isEmpty then return failure .invalid
    if let some r := decode (α := Request) s then return encode r
    if let some p := decode (α := Program) s then return encode p
    if let some v := decode (α := Result) s then return encode v
  | "check" =>
    if det || !clearance.isEmpty then return failure .invalid
    let checked := match decode (α := Request) s with
      | some r => check r.program (some r.context)
      | none => match decode (α := Program) s with
        | some p => check p none
        | none => .error .invalid
    return match checked with | .ok _ => "ok\n" | .error e => failure e
  | "eval" =>
    if det || !clearance.isEmpty then return failure .invalid
    if let some r := decode (α := Request) s then return encode (eval r)
  | "witnesses" =>
    if det || !clearance.isEmpty then return failure .invalid
    return runWitnesses s
  | "observe" =>
    if !det then return failure .invalid
    if let some r := decode (α := Request) s then
      return renderTranscript (observe detHandle clearance r.program (execute r))
  | "observe-released" =>
    if !det then return failure .invalid
    if let some r := decode (α := Request) s then
      return renderTranscript (observeReleased detHandle clearance r.program (some r.context) (execute r))
  | _ => pure ()
  return failure .invalid

def flag (name : String) : String :=
  String.ofList ['-', '-'] ++ name

def parseArgs : List String → TagSet → Bool → Option (String × TagSet × Bool)
  | [path], clearance, det => some (path, clearance, det)
  | arg :: rest, clearance, false =>
    if arg == flag "det-handle" then parseArgs rest clearance true
    else if arg == flag "clearance" then
      match rest with
      | raw :: more => parseArgs more (parseClearance raw) false
      | [] => none
    else none
  | arg :: raw :: rest, _, true =>
    if arg == flag "clearance" then parseArgs rest (parseClearance raw) true
    else none
  | _, _, _ => none

def main (args : List String) : IO UInt32 := do
  let result ← try
    match args with
    | cmd :: rest =>
      match parseArgs rest [] false with
      | some (path, clearance, det) => do
        let some s := String.fromUTF8? (← IO.FS.readBinFile path) | pure (failure .invalid)
        pure (run cmd s clearance det)
      | none => pure (failure .invalid)
    | _ => pure (failure .invalid)
  catch _ => pure (failure .invalid)
  IO.print result
  return if result.startsWith "(error " then 1 else 0
