import DanaCore.RunProgress

namespace DanaCore

inductive SourceFailure (e : Code) (d : Label) : List Source → List SourceResult → Label → Prop
  | here {s ss events rest l} : d = l.join s.ty.accepted.outcome →
      SourceFailure e d (s::ss) ((events,.error e)::rest) l
  | later {s ss events rows rest l} : SourceFailure e d ss rest (l.join s.ty.accepted.outcome) →
      SourceFailure e d (s::ss) ((events,.ok rows)::rest) l

theorem prepared_count {ctx i ss xs results} (h : prepareFrom ctx i ss xs = some results) :
    ss.length = results.length := by
  induction ss generalizing i xs results with
  | nil => cases xs <;> cases h; rfl
  | cons s ss ih =>
    cases xs <;> simp [prepareFrom] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,tail,eq⟩ := h
    cases eq
    exact congrArg Nat.succ (ih tail)

theorem first_source {ss results l e d} (len : ss.length = results.length)
    (failed : gather ss results l = .error (e,d)) : SourceFailure e d ss results l := by
  induction ss generalizing results l with
  | nil => cases results <;> simp at len; cases failed
  | cons s ss ih =>
    cases results with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨events,status⟩ := x
      cases status with
      | error => cases failed; exact .here rfl
      | ok =>
        rw [gather] at failed
        cases eq : gather ss xs (l.join s.ty.accepted.outcome) with
        | error pair =>
          obtain ⟨code,label⟩ := pair
          rw [eq] at failed
          cases failed
          exact .later (ih (by simpa using len) eq)
        | ok pair => cases pair; rw [eq] at failed; cases failed

def sinkLabel (l : Label) (s : Sink) :=
  match s.ty.destination with | .dbUpsert .. => l.join s.ty.input.all | _ => l

inductive SinkFailure (bags : Array Rows) (d : Label) : Nat → List Sink → Label → Prop
  | collision {i s ss l rows db table keys} : bags[s.plan]? = some rows →
      s.ty.destination = .dbUpsert db table keys →
      ¬(rows.map (project s.ty.input.names keys)).Nodup →
      d = l.join s.ty.input.all → SinkFailure bags d i (s::ss) l
  | later {i s ss l rows x} : bags[s.plan]? = some rows → makeIntent i s rows = .ok x →
      SinkFailure bags d (i+1) ss (sinkLabel l s) → SinkFailure bags d i (s::ss) l

theorem first_sink {bags i ss l e d}
    (available : ∀ s ∈ ss, s.plan < bags.size)
    (failed : stage bags i ss l = .error (e,d)) :
    e = .duplicate ∧ SinkFailure bags d i ss l := by
  induction ss generalizing i l with
  | nil => cases failed
  | cons s ss ih =>
    have bound := available s List.mem_cons_self
    have lookup := Array.getElem?_eq_getElem (available s List.mem_cons_self)
    simp only [stage,lookup] at failed
    split at failed
    · rename_i err made
      cases failed
      unfold makeIntent at made
      cases dest : s.ty.destination with
      | stdout => rw [dest] at made; cases made
      | file path priv sanitize => rw [dest] at made; cases sanitize <;> cases made
      | dbUpsert db table keys =>
        by_cases dup : (bags[s.plan].map (project s.ty.input.names keys)).Nodup
        · simp [dest,dup] at made; cases made
        · simp [dest,dup] at made
          cases made
          exact ⟨rfl,.collision lookup dest dup (by simp)⟩
    rename_i x made
    split at failed <;> try contradiction
    rename_i pair rest
    cases pair
    cases failed
    obtain ⟨code,proof⟩ := ih (fun y hy => available y (List.mem_cons_of_mem _ hy)) rest
    exact ⟨code,.later lookup made proof⟩

inductive TestFailure (e : Code) (d : Label) : Label → List TestResult → Prop
  | here {l events label rest} : d = l.join label → TestFailure e d l ((events,label,.error e)::rest)
  | later {l events label rest} : TestFailure e d (l.join label) rest →
      TestFailure e d l ((events,label,.ok ())::rest)

theorem first_test {l tests e d} (failed : testStatus l tests = some (e,d)) : TestFailure e d l tests := by
  induction tests generalizing l with
  | nil => cases failed
  | cons t ts ih =>
    obtain ⟨events,label,status⟩ := t
    cases status with
    | error => cases failed; exact .here rfl
    | ok => exact .later (ih failed)

def trialResults (r : Request) :=
  (r.program.tests.zip r.tests).map fun (t,env) => testRun r.program r.context t env bottom

def rejection (r : Request) (sources : List SourceResult) (e : Code) (d : Label) :=
  SourceFailure e d r.program.sources sources bottom ∨
  ∃ inputs l, gather r.program.sources sources bottom = .ok (inputs,l) ∧
    let run := evaluatedPrefix r sources
    prefixContract r inputs.toArray 0 r.program.plans l run ∧
    (run.status = .error (e,d) ∨ ∃ next, run.status = .ok next ∧
      ((e = .duplicate ∧ SinkFailure run.bags d 0 r.program.sinks next) ∨
        ∃ intents label, stage run.bags 0 r.program.sinks next = .ok (intents,label) ∧
          TestFailure e d label (trialResults r)))

theorem failure_sound (r sources e d)
    (checked : check r.program (some r.context) = .ok ())
    (count : r.tests.length = r.program.tests.length)
    (prepared : prepareSources r.program r.context r.live = some sources)
    (failed : (execute r).result = .error e d) : rejection r sources e d := by
  simp only [execute,checked,count,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,prepared,finish,materialize] at failed
  cases g : gather r.program.sources sources bottom with
  | error pair =>
    obtain ⟨code,label⟩ := pair
    simp [evaluatedPrefix,g,Except.map] at failed
    obtain ⟨rfl,rfl⟩ := failed
    exact .inl (first_source (prepared_count prepared) g)
  | ok pair =>
    obtain ⟨inputs,l⟩ := pair
    have contract := live_progress _ _ _ _ checked prepared g
    refine .inr ⟨inputs,l,g,contract,?_⟩
    generalize evaluatedPrefix r sources = run at *
    obtain ⟨bags,status⟩ := run
    cases status with
    | error pair => cases pair; cases failed; exact .inl rfl
    | ok next =>
      refine .inr ⟨next,rfl,?_⟩
      have size : bags.size = r.program.plans.length := by
        simpa [prefixContract] using contract.2.1
      have available : ∀ s ∈ r.program.sinks, s.plan < bags.size := by
        intro s mem
        have h := sink_plan (checked_sink checked s mem).1
        obtain ⟨_,found,_⟩ := Option.map_eq_some_iff.mp h
        rw [size]
        exact (List.getElem?_eq_some_iff.mp found).choose
      simp only [Except.map] at failed
      split at failed
      · rename_i h
        cases failed
        exact .inl (first_sink available h)
      rename_i intents label stagedOk
      split at failed <;> try contradiction
      rename_i test
      cases failed
      exact .inr ⟨intents,label,stagedOk,first_test test⟩

end DanaCore
