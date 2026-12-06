import DanaCore.RequestSafety

namespace DanaCore

theorem checked_each {f : α → Except Code Unit} {xs} (ok : checkEach f xs = .ok ()) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [checkEach] at ok
    split at ok
    · cases ok
    rename_i head
    intro y member
    rcases List.mem_cons.mp member with rfl|tail
    · exact head
    · exact ih ok y tail

theorem checked_sink {p ctx} (ok : check p (some ctx) = .ok ()) (s) (member : s ∈ p.sinks) :
    verifySink p s (some ctx) = .ok () ∧ (interpretsCells s = true → p.sources.all trustedSource = true) := by
  unfold check at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i sinks
  have h := checked_each sinks s member
  change checkSink p s (some ctx) = .ok () at h
  unfold checkSink at h
  split at h
  · cases h
  rename_i verified
  split at h
  · cases h
  exact ⟨verified,by simpa using (by assumption : ¬(interpretsCells s && !p.sources.all trustedSource) = true)⟩

theorem intent_index {i s rows x} (h : makeIntent i s rows = .ok x) : x.sink = i := by
  unfold makeIntent at h
  cases d : s.ty.destination with
  | stdout => simp [d] at h; cases h; rfl
  | file _ _ sanitize => cases sanitize <;> simp [d] at h <;> cases h <;> rfl
  | dbUpsert _ _ keys =>
    by_cases unique : (rows.map (project s.ty.input.names keys)).Nodup <;>
      simp [d,unique] at h
    all_goals cases h
    rfl

theorem staged {bags i ss l xs d} (ok : stage bags i ss l = .ok (xs,d)) :
    ∀ x ∈ xs, ∃ j s rows, ss[j]? = some s ∧ x.sink = i+j ∧
      bags[s.plan]? = some rows ∧ makeIntent (i+j) s rows = .ok x := by
  induction ss generalizing i l xs with
  | nil => simp [stage] at ok; simp [ok.1]
  | cons s ss ih =>
    rw [stage] at ok
    split at ok
    · cases ok
    rename_i rows lookup
    dsimp only at ok
    generalize (match s.ty.destination with | .dbUpsert .. => l.join s.ty.input.all | _ => l) = next at ok
    split at ok
    · cases ok
    rename_i x made
    split at ok
    · cases ok
    rename_i ys _ rest
    cases ok
    intro y member
    rcases List.mem_cons.mp member with rfl|tail
    · exact ⟨0,s,rows,rfl,intent_index made,lookup,made⟩
    · obtain ⟨j,t,vs,found,index,get,out⟩ := ih rest y tail
      rw [show i+1+j = i+(j+1) by omega] at index out
      exact ⟨j+1,t,vs,found,index,get,out⟩

def emitted : Result → List Intent
  | .error .. => []
  | .ok _ _ xs _ => xs

def authorizedIntent (p : Program) (ctx : Context) (x : Intent) : Prop :=
  ∃ s rows, p.sinks[x.sink]? = some s ∧ verifySink p s (some ctx) = .ok () ∧
    makeIntent x.sink s rows = .ok x

theorem emitted_authorized (r : Request) :
    ∀ x ∈ emitted (execute r).result, authorizedIntent r.program r.context x := by
  unfold execute
  split
  · simp [emitted]
  rename_i checked
  split
  · simp [emitted]
  split
  · simp [emitted]
  simp only [finish]
  split
  · simp [emitted]
  split
  · simp [emitted]
  rename_i stagedOk
  split
  · simp [emitted]
  intro x member
  obtain ⟨j,s,rows,found,index,_,made⟩ := staged stagedOk x member
  simp only [Nat.zero_add] at index made
  exact ⟨s,rows,index.symm ▸ found,(checked_sink checked s (List.mem_of_getElem? found)).1,index.symm ▸ made⟩

end DanaCore

namespace DanaCore

def trustedInputs (ss : List Source) (xs : List Input) :=
  (ss.zip xs).filterMap fun (s,x) => if trustedSource s then some x else none

theorem recover_trusted {ctx i ss xs results}
    (framed : prepareFrom ctx i ss xs = some results) (trusted : ss.all trustedSource = true) :
    trustedInputs ss xs = xs := by
  induction ss generalizing i xs results with
  | nil => cases xs <;> simp_all [prepareFrom,trustedInputs]
  | cons s ss ih =>
    cases xs <;> simp [prepareFrom] at framed
    simp only [Option.bind_eq_some_iff] at framed
    obtain ⟨_,_,_,rest,_⟩ := framed
    simp at trusted
    simp [trustedInputs,trusted.1]
    exact ih rest (List.all_eq_true.mpr trusted.2)

def interpretingIntents (p : Program) (r : Result) :=
  (emitted r).filter fun x => (p.sinks[x.sink]?.map interpretsCells).getD false

def interpretingTrace (p : Program) (run : Execution) :=
  (run.targets,run.requests,interpretingIntents p run.result)

theorem bound_only (p : Program) (r : Result)
    (boundData : ∀ s ∈ p.sinks, interpretsCells s = false) :
    interpretingIntents p r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x member
  have h := (List.mem_filter.mp member).2
  cases found : p.sinks[x.sink]? with
  | none => simp [found] at h
  | some s => simp [found,boundData s (List.mem_of_getElem? found)] at h

theorem interpreting_equal (p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (trusted : trustedInputs p.sources a.inputs = trustedInputs p.sources b.inputs)
    (primitives : a.inputs = b.inputs → a.permutations = b.permutations ∧ a.macs = b.macs)
    (same : validationEvents ctx p.sources a.inputs = validationEvents ctx p.sources b.inputs) :
    interpretingTrace p (execute ⟨p,ctx,a,tests⟩) = interpretingTrace p (execute ⟨p,ctx,b,tests⟩) := by
  by_cases all : p.sources.all trustedSource = true
  · rw [recover_trusted left all,recover_trusted right all] at trusted
    obtain ⟨draws,prf⟩ := primitives trusted
    have eq : a = b := by cases a; cases b; simp_all
    rw [eq]
  · have boundData : ∀ s ∈ p.sinks, interpretsCells s = false := by
      intro s member
      exact Bool.eq_false_iff.mpr (fun h => all ((checked_sink checked s member).2 h))
    obtain ⟨targets,events⟩ := interpreting_control p ctx tests a b x y left right same
    simp only [interpretingTrace,targets,events,bound_only p _ boundData]

end DanaCore

namespace DanaCore

def safeCell (v : Value) : Prop :=
  ∀ s, v.payload = .text s → (∃ raw, s = "'" ++ raw) ∨ hazardous s = false

theorem serialized_safe (pair) : safeCell (serializeCell pair) := by
  intro s eq
  unfold serializeCell at eq
  split at eq
  · simp only [Payload.text.injEq] at eq
    subst s
    unfold sanitizeText
    split
    · exact Or.inl ⟨_,rfl⟩
    · right; simp_all
  · grind

theorem sanitized_intent {i s rows x path priv}
    (file : s.ty.destination = .file path priv true)
    (made : makeIntent i s rows = .ok x) :
    ∀ row ∈ x.rows, ∀ v ∈ row, safeCell v := by
  simp [makeIntent,file] at made
  cases made
  intro row member v hv
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp member
  obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hv
  exact serialized_safe pair

def safeExecution (r : Request) : Prop :=
  let run := execute r
  (∀ d ∈ run.targets, ∃ s ∈ r.program.sinks, s.ty.destination = d ∧
    verifySink r.program s (some r.context) = .ok ()) ∧
  (∀ e ∈ run.requests, ∃ i s, r.program.sources[i]? = some s ∧ authorizedRequest r.context s i e) ∧
  (∀ x ∈ emitted run.result, authorizedIntent r.program r.context x ∧
    ∀ s path priv, r.program.sinks[x.sink]? = some s → s.ty.destination = .file path priv true →
      ∀ row ∈ x.rows, ∀ v ∈ row, safeCell v)

theorem execution_safe (r : Request) : safeExecution r := by
  refine ⟨?_,execution_requests_authorized r,?_⟩
  · unfold execute
    split
    · simp
    rename_i checked
    split
    · simp
    split
    · simp
    intro d member
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp member
    exact ⟨s,hs,rfl,(checked_sink checked s hs).1⟩
  · intro x hx
    have h := emitted_authorized r x hx
    refine ⟨h,?_⟩
    obtain ⟨s,rows,found,_,made⟩ := h
    intro t path priv lookup file
    rw [found] at lookup
    cases lookup
    exact sanitized_intent file made

theorem integrity (p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (trusted : trustedInputs p.sources a.inputs = trustedInputs p.sources b.inputs)
    (primitives : a.inputs = b.inputs → a.permutations = b.permutations ∧ a.macs = b.macs) :
    safeExecution ⟨p,ctx,a,tests⟩ ∧ safeExecution ⟨p,ctx,b,tests⟩ ∧
    (validationEvents ctx p.sources a.inputs = validationEvents ctx p.sources b.inputs →
      interpretingTrace p (execute ⟨p,ctx,a,tests⟩) = interpretingTrace p (execute ⟨p,ctx,b,tests⟩)) :=
  ⟨execution_safe _,execution_safe _,interpreting_equal p ctx tests a b x y checked left right trusted primitives⟩

end DanaCore
