import DanaCore.RequestObservation

namespace DanaCore

def newlyVisible (L : TagSet) (before after : TableTy) : Bool :=
  after.membership.within L && (!before.membership.within L ||
    (before.fields.zip after.fields).any (fun (a,b) => !a.label.within L && b.label.within L))

def releasedProjection (L : TagSet) (p : Program) (ctx : Context) (i : Nat) (rows : Rows) :
    Option (Nat × List String) :=
  if ctx.approvals.any (·.1 == i) then
    match p.plans[i]? with
    | none => none
    | some q =>
      match releaseType p i q.op none with
      | .error _ => none
      | .ok before =>
        if newlyVisible L before q.ty then
          let projected := rows.map fun row => (put (visibleRow L q.ty row)).render
          some (i,if q.ty.order.within L then projected else projected.mergeSort)
        else none
  else none

def releaseTrace (L : TagSet) (r : Request) : List (Nat × List String) :=
  if r.context.approvals.isEmpty || r.tests.length != r.program.tests.length then [] else
  match check r.program (some r.context),prepareSources r.program r.context r.live with
  | .ok (),some sources =>
    (evaluatedPrefix r sources).bags.toList.zipIdx.filterMap fun (rows,i) =>
      releasedProjection L r.program r.context i rows
  | _,_ => []

theorem no_release (L r) (empty : r.context.approvals = []) : releaseTrace L r = [] := by
  simp [releaseTrace,empty]

theorem release_authorized (L r i projection) (h : (i,projection) ∈ releaseTrace L r) :
    ∃ reason tags, (i,reason,tags) ∈ r.context.approvals := by
  unfold releaseTrace at h
  split at h
  · contradiction
  split at h
  · obtain ⟨⟨rows,j⟩,_,eq⟩ := List.mem_filterMap.mp h
    change releasedProjection L r.program r.context j rows = some (i,projection) at eq
    unfold releasedProjection at eq
    split at eq
    · rename_i approved
      obtain ⟨⟨k,reason,tags⟩,member,idx⟩ := List.any_eq_true.mp approved
      simp at idx
      subst k
      split at eq <;> try cases eq
      split at eq <;> try cases eq
      split at eq <;> cases eq
      exact ⟨reason,tags,member⟩
    · cases eq
  · contradiction

end DanaCore
