namespace DanaCore

private def maxPatternBytes : Nat := 128
private def maxNfaStates : Nat := 256
private def maxPatternDepth : Nat := 16
private def maxQuantifierRep : Nat := 64
private def maxCompileSteps : Nat := 1024

private inductive CharMatch where
  | any
  | lit (c : Char)
  | digit
  | word
  | space
  | cls (negated : Bool) (ranges : List (Char × Char))
deriving Repr, BEq

private def CharMatch.matches (m : CharMatch) (c : Char) : Bool :=
  match m with
  | .any => true
  | .lit k => k == c
  | .digit => '0' ≤ c && c ≤ '9'
  | .word => ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c == '_'
  | .space => c == ' ' || c == '\t' || c == '\n' || c == '\r'
  | .cls negated ranges =>
    let hit := ranges.any fun (lo, hi) => lo ≤ c && c ≤ hi
    if negated then !hit else hit

private inductive NfaState where
  | matchCh (m : CharMatch) (next : Nat)
  | split (a b : Nat)
  | jump (next : Nat)
  | accept
deriving Repr, BEq

private inductive PatNode where
  | empty
  | atom (m : CharMatch)
  | seq (items : List PatNode)
  | alt (branches : List PatNode)
  | repeat (node : PatNode) (min : Nat) (max : Option Nat)
deriving Repr, BEq

private def isEscapable (c : Char) : Bool :=
  ['\\', '.', '-', '[', ']', '(', ')', '{', '}', '*', '+', '?', '|', '^', '$'].contains c

private def isForbiddenAtom (c : Char) : Bool :=
  ['*', '+', '?', '{', '}', ']', '^', '$', '|', ')'].contains c

private def isQuantStart (c : Char) : Bool :=
  ['*', '+', '?', '{'].contains c

private def parseEscape (cs : Array Char) (pos : Nat) : Option (CharMatch × Nat) :=
  match cs[pos]? with
  | some 'd' => some (.digit, pos + 1)
  | some 'w' => some (.word, pos + 1)
  | some 's' => some (.space, pos + 1)
  | some c => if isEscapable c then some (.lit c, pos + 1) else none
  | none => none

private def parseClassChar (cs : Array Char) (pos : Nat) : Option (Char × Nat) :=
  match cs[pos]? with
  | some '\\' =>
    match cs[pos + 1]? with
    | some e => if isEscapable e then some (e, pos + 2) else none
    | none => none
  | some c => some (c, pos + 1)
  | none => none

private def parseClassLoop (cs : Array Char) (negated : Bool) (fuel : Nat) (pos : Nat)
    (acc : List (Char × Char)) : Option (CharMatch × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match cs[pos]? with
    | none => none
    | some ']' =>
      if acc.isEmpty then none else some (.cls negated acc.reverse, pos + 1)
    | some '\\' =>
      match cs[pos + 1]? with
      | some 'd' => parseClassLoop cs negated fuel (pos + 2) (('0', '9') :: acc)
      | some 'w' =>
        parseClassLoop cs negated fuel (pos + 2)
          (('_', '_') :: ('a', 'z') :: ('A', 'Z') :: ('0', '9') :: acc)
      | some 's' =>
        parseClassLoop cs negated fuel (pos + 2)
          (('\r', '\r') :: ('\n', '\n') :: ('\t', '\t') :: (' ', ' ') :: acc)
      | _ =>
        match parseClassChar cs pos with
        | none => none
        | some (lo, p1) =>
          if cs[p1]? == some '-' && cs[p1 + 1]? != some ']' then
            match parseClassChar cs (p1 + 1) with
            | some (hi, p2) =>
              if lo > hi then none else parseClassLoop cs negated fuel p2 ((lo, hi) :: acc)
            | none => none
          else
            parseClassLoop cs negated fuel p1 ((lo, lo) :: acc)
    | some _ =>
      match parseClassChar cs pos with
      | none => none
      | some (lo, p1) =>
        if cs[p1]? == some '-' && cs[p1 + 1]? != some ']' then
          match parseClassChar cs (p1 + 1) with
          | some (hi, p2) =>
            if lo > hi then none else parseClassLoop cs negated fuel p2 ((lo, hi) :: acc)
          | none => none
        else
          parseClassLoop cs negated fuel p1 ((lo, lo) :: acc)

private def parseClass (cs : Array Char) (pos : Nat) : Option (CharMatch × Nat) :=
  let (negated, p0) := if cs[pos]? == some '^' then (true, pos + 1) else (false, pos)
  parseClassLoop cs negated (cs.size + 1) p0 []

private def parseNatLoop (cs : Array Char) (fuel : Nat) (pos : Nat) (acc : Nat) (count : Nat) :
    Option (Nat × Nat) :=
  match fuel with
  | 0 => if count == 0 then none else some (acc, pos)
  | fuel + 1 =>
    match cs[pos]? with
    | some c =>
      if '0' ≤ c && c ≤ '9' then
        let next := acc * 10 + (c.toNat - '0'.toNat)
        if next > maxQuantifierRep then none
        else parseNatLoop cs fuel (pos + 1) next (count + 1)
      else if count == 0 then none else some (acc, pos)
    | none => if count == 0 then none else some (acc, pos)

private def parseQuantifier (cs : Array Char) (atom : PatNode) (pos : Nat) :
    Option (PatNode × Nat) := do
  let (res, p1) ← match cs[pos]? with
    | some '*' => some (.repeat atom 0 none, pos + 1)
    | some '+' => some (.repeat atom 1 none, pos + 1)
    | some '?' => some (.repeat atom 0 (some 1), pos + 1)
    | some '{' => do
      let (lo, pA) ← parseNatLoop cs (cs.size + 1) (pos + 1) 0 0
      let (hiOpt, pB) ←
        if cs[pA]? == some ',' then
          if cs[pA + 1]? == some '}' then some (none, pA + 1)
          else do
            let (hi, pC) ← parseNatLoop cs (cs.size + 1) (pA + 1) 0 0
            if hi < lo then none else some (some hi, pC)
        else some (some lo, pA)
      if cs[pB]? != some '}' then none
      some (.repeat atom lo hiOpt, pB + 1)
    | _ => return (atom, pos)
  if cs[p1]?.any isQuantStart then none else some (res, p1)

mutual
private def parseAlt (cs : Array Char) (fuel : Nat) (depth : Nat) (pos : Nat) :
    Option (PatNode × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (first, p1) ← parseSeq cs fuel depth pos []
    let (branches, pEnd) ← parseAltMore cs fuel depth p1 [first]
    match branches with
    | [one] => some (one, pEnd)
    | many => some (.alt many, pEnd)

private def parseAltMore (cs : Array Char) (fuel : Nat) (depth : Nat) (pos : Nat)
    (acc : List PatNode) : Option (List PatNode × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if cs[pos]? == some '|' then do
      let (next, p1) ← parseSeq cs fuel depth (pos + 1) []
      parseAltMore cs fuel depth p1 (next :: acc)
    else
      some (acc.reverse, pos)

private def parseSeq (cs : Array Char) (fuel : Nat) (depth : Nat) (pos : Nat)
    (acc : List PatNode) : Option (PatNode × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match cs[pos]? with
    | none | some '|' | some ')' =>
      match acc.reverse with
      | [] => some (.empty, pos)
      | [one] => some (one, pos)
      | many => some (.seq many, pos)
    | some _ => do
      let (atom, p1) ← parseAtom cs fuel depth pos
      let (item, p2) ← parseQuantifier cs atom p1
      parseSeq cs fuel depth p2 (item :: acc)

private def parseAtom (cs : Array Char) (fuel : Nat) (depth : Nat) (pos : Nat) :
    Option (PatNode × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match cs[pos]? with
    | none => none
    | some '(' =>
      if depth ≥ maxPatternDepth then none
      else do
        let (inner, p1) ← parseAlt cs fuel (depth + 1) (pos + 1)
        if cs[p1]? != some ')' then none
        some (inner, p1 + 1)
    | some '[' => do
      let (m, p1) ← parseClass cs (pos + 1)
      some (.atom m, p1)
    | some '.' => some (.atom .any, pos + 1)
    | some '\\' => do
      let (m, p1) ← parseEscape cs (pos + 1)
      some (.atom m, p1)
    | some c =>
      if isForbiddenAtom c then none else some (.atom (.lit c), pos + 1)
end

private def pushState (states : Array NfaState) (st : NfaState) :
    Option (Nat × Array NfaState) :=
  if states.size ≥ maxNfaStates then none
  else some (states.size, states.push st)

private def isEmptyNode : PatNode → Bool
  | .empty => true
  | .atom _ => false
  | .seq items => isEmptyNodeList items
  | .alt [] => false
  | .alt branches => isEmptyNodeList branches
  | .repeat inner _ max => max == some 0 || isEmptyNode inner
where
  isEmptyNodeList : List PatNode → Bool
    | [] => true
    | x :: xs => isEmptyNode x && isEmptyNodeList xs

private def compileNode (fuel : Nat) (node : PatNode) (nextState : Nat)
    (states : Array NfaState) (stepsLeft : Nat) : Option (Nat × Array NfaState × Nat) :=
  match fuel, stepsLeft with
  | 0, _ | _, 0 => none
  | fuel + 1, steps + 1 =>
    match node with
    | .empty => some (nextState, states, steps)
    | .atom m => do
      let (idx, st') ← pushState states (.matchCh m nextState)
      some (idx, st', steps)
    | .seq items =>
      items.reverse.foldlM (fun (target, st, rem) item => compileNode fuel item target st rem)
        (nextState, states, steps)
    | .alt branches => do
      let (compiled, st1, rem1) ← branches.foldlM (fun (acc, st, rem) b => do
        let (entry, st', rem') ← compileNode fuel b nextState st rem
        some (entry :: acc, st', rem')) ([], states, steps)
      match compiled with
      | [] => none
      | last :: rest => do
        let (acc, st2) ← rest.foldlM (fun (acc, st) entry => pushState st (.split entry acc)) (last, st1)
        some (acc, st2, rem1)
    | .repeat inner min max =>
      if max == some 0 || isEmptyNode inner then
        some (nextState, states, steps)
      else do
        let (target0, st0, rem0) ← match max with
          | none => do
            let (splitIdx, stA) ← pushState states (.jump nextState)
            let (body, stB, remB) ← compileNode fuel inner splitIdx stA steps
            some (splitIdx, stB.set! splitIdx (.split body nextState), remB)
          | some hi =>
            let optCount := hi - min
            (List.replicate optCount ()).foldlM (fun (optT, st, rem) _ => do
              let (body, stA, remA) ← compileNode fuel inner optT st rem
              let (sp, stB) ← pushState stA (.split body optT)
              some (sp, stB, remA)) (nextState, states, steps)
        (List.replicate min ()).foldlM
          (fun (t, st, rem) _ => compileNode fuel inner t st rem) (target0, st0, rem0)

private def hasNoControls (s : String) : Bool :=
  s.toList.all fun c => c.toNat ≥ 32 && c.toNat != 127

private def countTrailingBackslashes : List Char → Nat
  | '\\' :: rest => countTrailingBackslashes rest + 1
  | _ => 0

private def stripAnchors (s : String) : String :=
  let s1 := if s.startsWith "^" then (s.drop 1).toString else s
  if s1.endsWith "$" then
    let body := (s1.dropEnd 1).toString
    if countTrailingBackslashes body.toList.reverse % 2 == 0 then body else s1
  else s1

private structure CompiledNfa where
  states : Array NfaState
  start : Nat
  accept : Nat

private def compilePattern (pat : String) : Option CompiledNfa := do
  if pat.isEmpty || pat.utf8ByteSize > maxPatternBytes || !hasNoControls pat then none
  let stripped := stripAnchors pat
  if stripped.isEmpty then none
  let cs := stripped.toList.toArray
  let fuel := cs.size * 4 + 32
  let (ast, endPos) ← parseAlt cs fuel 0 0
  if endPos != cs.size then none
  let (accept, st0) ← pushState #[] .accept
  let (start, st1, _) ← compileNode maxCompileSteps ast accept st0 maxCompileSteps
  some ⟨st1, start, accept⟩

def validPattern (pat : String) : Bool :=
  (compilePattern pat).isSome

private def epsStep (states : Array NfaState) (fuel : Nat) (stack : List Nat)
    (active : Array Bool) : Array Bool :=
  match fuel, stack with
  | 0, _ | _, [] => active
  | fuel + 1, s :: rest =>
    match states[s]? with
    | some (.jump a) =>
      if active.getD a false then epsStep states fuel rest active
      else epsStep states fuel (a :: rest) (active.set! a true)
    | some (.split a b) =>
      let (st1, act1) :=
        if active.getD a false then (rest, active)
        else (a :: rest, active.set! a true)
      let (st2, act2) :=
        if act1.getD b false then (st1, act1)
        else (b :: st1, act1.set! b true)
      epsStep states fuel st2 act2
    | _ => epsStep states fuel rest active

private def addEpsClosure (states : Array NfaState) (active : Array Bool) (seed : Nat) :
    Array Bool :=
  if active.getD seed false then active
  else epsStep states (states.size * 2 + 2) [seed] (active.set! seed true)

def matchPattern (pat : String) (input : String) : Bool :=
  match compilePattern pat with
  | none => false
  | some nfa =>
    let init := addEpsClosure nfa.states (Array.replicate nfa.states.size false) nfa.start
    let final := input.toList.foldl (fun curr ch =>
      let blank := Array.replicate nfa.states.size false
      (List.range nfa.states.size).foldl (fun next idx =>
        if curr.getD idx false then
          match nfa.states[idx]? with
          | some (.matchCh m out) =>
            if m.matches ch then addEpsClosure nfa.states next out else next
          | _ => next
        else next) blank) init
    final.getD nfa.accept false

end DanaCore
