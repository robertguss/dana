import DanaCore

namespace DanaCore

private def runPages (mode : Pages) (pages : List PageMeta) : List Query × Bool :=
  let (events, result) := paginate 0 "example.org" "/items" mode ["next"] pages
  (events.map RequestEvent.query, result.isOk)

private def numberedMode := Pages.pageNumber "p" 10 "items" "more" 2
private def q1 : Query := [("p","1"),("per_page","10")]
private def q2 : Query := [("p","2"),("per_page","10")]

example : runPages numberedMode [.hasMore false] = ([q1], true) := by decide
example : runPages numberedMode [.hasMore true, .hasMore false] = ([q1,q2], true) := by decide
example : runPages numberedMode [.hasMore true, .hasMore true] = ([q1,q2], false) := by decide
example : runPages numberedMode [.hasMore true] = ([q1,q2], false) := by decide
example : runPages (.single "items") [.stop] = ([[]], true) := by decide
example : runPages (.single "items") [.stop,.stop] = ([[]], false) := by decide
example : runPages (.single "items") [.malformedMeta] = ([[]], false) := by decide

private def cursors := Pages.cursor "after" "items" "token" 3
example : runPages cursors [.cursor (some "a&b"),.cursor none] =
    ([[],[("after","a&b")]],true) := by decide
example : runPages cursors [.cursor (some "a"),.cursor (some "a")] =
    ([[],[("after","a")]],false) := by decide
example : runPages cursors [.cursor (some "\n")] = ([[]],false) := by decide

private def target : LinkTarget := ⟨"https","example.org",443,"/items",[("next","2")]⟩
private def links := Pages.linkHeader "items" 2
example : runPages links [.link (some target),.link none] =
    ([[],[("next","2")]],true) := by decide
example : runPages links [.link (some {target with host := "other.org"})] =
    ([[]],false) := by decide
example : runPages links [.link (some {target with query := [("other","2")]})] =
    ([[]],false) := by decide

end DanaCore

#print axioms DanaCore.pagination_targets
#print axioms DanaCore.indexed_unique
#print axioms DanaCore.dedupe_unique
#print axioms DanaCore.certified_recovery
#print axioms DanaCore.join_multiplicity
#print axioms DanaCore.limit_singleton

#print axioms DanaCore.observer_respects_low
#print axioms DanaCore.couple_visible_bags

#print axioms DanaCore.unary_sound
#print axioms DanaCore.float_sound
#print axioms DanaCore.binary_sound
#print axioms DanaCore.expression_sound
#print axioms DanaCore.pagination_noninterference
#print axioms DanaCore.regroup_bound
#print axioms DanaCore.window_bound
#print axioms DanaCore.unique_matches
#print axioms DanaCore.interpreting_control
#print axioms DanaCore.uniform_coupling
#print axioms DanaCore.live_authorized
#print axioms DanaCore.protected_agent_ack
#print axioms DanaCore.intent_respects_low
#print axioms DanaCore.admission_keys
#print axioms DanaCore.quarantine_sound

namespace DanaCore

private def witnesses := include_str "witnesses.sexpr"

private def verifyWitnesses : Nat → List String → IO Unit
  | 0, [""] => pure ()
  | n+1, input :: requests :: expected :: tail => do
    let some r := decode (α := Request) (input ++ "\n")
      | throw (IO.userError s!"Invalid witness with {n} remaining")
    let run := execute r
    unless encode run.requests == requests ++ "\n" && encode run.result == expected ++ "\n" do
      throw (IO.userError s!"Unexpected execution with {n} remaining")
    verifyWitnesses n tail
  | _,_ => throw (IO.userError "Incomplete witness corpus")

#eval verifyWitnesses 50 (witnesses.splitOn "\n")

end DanaCore
#print axioms DanaCore.admission_rows
#print axioms DanaCore.execution_requests_authorized
#print axioms DanaCore.integrity

#print axioms DanaCore.right_multiplicity
#print axioms DanaCore.indexed_join
#print axioms DanaCore.protected_transcript
#print axioms DanaCore.checked_admission
#print axioms DanaCore.reduction_sound
#print axioms DanaCore.partitions_erase
#print axioms DanaCore.summary_contributors
#print axioms DanaCore.row_count_bound
#print axioms DanaCore.row_expression
#print axioms DanaCore.intent_sound
#print axioms DanaCore.no_release
#print axioms DanaCore.release_authorized
#print axioms DanaCore.checked_derivation
#print axioms DanaCore.shuffle_result
#print axioms DanaCore.coupled_execution
#print axioms DanaCore.selection_preservation
#print axioms DanaCore.joined_rows
#print axioms DanaCore.join_schema
#print axioms DanaCore.evaluated_read
#print axioms DanaCore.normalize_sound
#print axioms DanaCore.covers_unique
#print axioms DanaCore.left_copy_bound
#print axioms DanaCore.right_copy_bound
#print axioms DanaCore.graph_induction

namespace DanaCore

private def observedTable : TableTy :=
  let field := Field.mk "id" ⟨.text,true⟩ ⟨[],.untrusted⟩ ⟨.current,[]⟩ .raw
  ⟨[field,{field with name := "private", label := ⟨["pii"],.untrusted⟩}],
   bottom,⟨["health"],.trusted⟩,⟨[],false⟩,bottom⟩

private def observedRows : Rows :=
  let null := Value.mk ⟨.text,true⟩ .none
  let text := Value.mk ⟨.text,true⟩ (.text "abc")
  [[null,text],[text,null],[text,null]]

#eval show IO Unit from do
    let h := "[UNTRUSTED_TEXT:sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad:len=3]"
    let masked := "(\"" ++ h ++ "\" \"[REDACTED:pii]\")"
    unless observeRows (fun _ => h) [] observedTable observedRows ==
      some [masked,masked,"(((text true) none) \"[REDACTED:pii]\")"] do
      throw (IO.userError "Observer rendering mismatch")

end DanaCore
#print axioms DanaCore.join_singleton
#print axioms DanaCore.schema_step
#print axioms DanaCore.join_preserves
#print axioms DanaCore.filter_preserves
#print axioms DanaCore.limit_preserves
#print axioms DanaCore.sort_preserves
#print axioms DanaCore.rename_preserves
#print axioms DanaCore.distinct_preserves
#print axioms DanaCore.dedupe_preserves
#print axioms DanaCore.select_preserves
#print axioms DanaCore.drop_preserves
#print axioms DanaCore.union_preserves
#print axioms DanaCore.redact_preserves
#print axioms DanaCore.derive_preserves
#print axioms DanaCore.wider_preserves
#print axioms DanaCore.longer_preserves
#print axioms DanaCore.shuffle_preserves
#print axioms DanaCore.declassify_preserves
#print axioms DanaCore.pseudo_preserves
#print axioms DanaCore.groups_preserve
#print axioms DanaCore.cells_preserve
#print axioms DanaCore.summary_preserves
#print axioms DanaCore.window_preserves
#print axioms DanaCore.checked_step
#print axioms DanaCore.live_prefix_schema
#print axioms DanaCore.execution_schema
#print axioms DanaCore.offline_schema
#print axioms DanaCore.schema_soundness
#print axioms DanaCore.confidentiality
#print axioms DanaCore.release_rendering
#print axioms DanaCore.observer_noninterference

namespace DanaCore

#eval show IO Unit from do
  let cases := (witnesses.splitOn "\n").filter (·.contains "(declassify 0 \"released\"")
  let [a,b,c] := cases.filterMap (fun s => decode (α := Request) (s ++ "\n"))
    | throw (IO.userError "Expected three approved requests")
  let view := releaseViews (fun _ => "") []
  let expected := [(1,["(((int false) 1) ((int false) 2) \"[REDACTED:health]\")"])]
  unless view a == expected && view b == expected && view c != expected do
    throw (IO.userError "Release projection lost an approved value or disclosed a hidden field")

end DanaCore

#print axioms DanaCore.join_grain
#print axioms DanaCore.summary_grain
#print axioms DanaCore.wider_grain
#print axioms DanaCore.live_keys
#print axioms DanaCore.offline_keys
#print axioms DanaCore.indexed_keys
#print axioms DanaCore.match_erase
#print axioms DanaCore.left_mass
#print axioms DanaCore.right_mass
#print axioms DanaCore.left_inherited
#print axioms DanaCore.right_inherited
#print axioms DanaCore.retained_rows
#print axioms DanaCore.recovered_mass
#print axioms DanaCore.current_operands
#print axioms DanaCore.operand_mass
#print axioms DanaCore.expression_current
#print axioms DanaCore.group_bound
#print axioms DanaCore.frame_bound
#print axioms DanaCore.exact_selection
#print axioms DanaCore.summary_current
#print axioms DanaCore.join_current
#print axioms DanaCore.dedupe_current
#print axioms DanaCore.suppression_current
#print axioms DanaCore.grain_soundness
