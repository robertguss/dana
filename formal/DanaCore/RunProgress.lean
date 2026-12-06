import DanaCore.PlanProgress

namespace DanaCore

def planLabel (l : Label) (qs : List Plan) := qs.foldl (fun a q => a.join q.ty.outcome) l

def prefixContract (r : Request) (inputs : Array (Rows × Rows)) (start : Nat)
    (remaining : List Plan) (l : Label) (run : PrefixResult) :=
  typedBags r.program run.bags ∧
  match run.status with
  | .ok d => run.bags.size = start + remaining.length ∧ d = planLabel l remaining
  | .error (e,d) => ∃ before q after,
      remaining = before ++ q::after ∧ run.bags.size = start + before.length ∧
      d = (planLabel l before).join q.ty.outcome ∧
      evalPlan r.program run.bags.size q inputs run.bags r.live.permutations r.live.macs = .error e ∧
      planFailure r.program run.bags.size q.op run.bags r.live.permutations r.live.macs e

theorem run_progress (r inputs remaining bags l)
    (checked : check r.program (some r.context) = .ok ())
    (count : inputs.size = r.program.sources.length) (admitted : admittedInputs r.program inputs)
    (prior : typedBags r.program bags) (suffix : r.program.plans.drop bags.size = remaining) :
    prefixContract r inputs bags.size remaining l (runPlans r inputs remaining bags l) := by
  induction remaining generalizing bags l with
  | nil => exact ⟨prior,rfl,rfl⟩
  | cons q qs ih =>
    have lookup : r.program.plans[bags.size]? = some q := by simpa using congrArg List.head? suffix
    have mem : (q,bags.size) ∈ r.program.plans.zipIdx := by
      simp [List.mem_zipIdx_iff_le_and_getElem?_sub,lookup]
    have inferred := (graph_checked checked).2 _ mem
    have parents := parents_typed rfl prior
    rw [runPlans]
    split
    · rename_i code failed
      obtain ⟨_,t,raw,fields⟩ := inferred_raw inferred
      have same : evalPlan r.program bags.size ⟨t,q.op⟩ inputs bags r.live.permutations r.live.macs =
          evalPlan r.program bags.size q inputs bags r.live.permutations r.live.macs :=
        eval_fields fields.symm
      exact ⟨prior,[],q,qs,rfl,rfl,rfl,failed,
        plan_progress _ _ _ _ _ _ _ _ _ _ checked count parents raw (same.trans failed)⟩
    rename_i rows ok
    have typed := checked_step _ _ _ _ _ _ _ _ _ checked admitted parents inferred ok
    have tail : r.program.plans.drop (bags.push rows).size = qs := by
      rw [Array.size_push,← List.drop_drop,suffix]
      rfl
    obtain ⟨valid,status⟩ := ih _ (l.join q.ty.outcome) (typed_push prior lookup typed) tail
    refine ⟨valid,?_⟩
    split at status
    · rename_i d eq
      exact ⟨by simp at status ⊢; omega,status.2⟩
    · rename_i e d eq
      obtain ⟨before,x,after,rfl,size,label,failed,reason⟩ := status
      exact ⟨q::before,x,after,rfl,by simp at size ⊢; omega,label,failed,reason⟩

theorem gather_length (ss results l inputs d) (ok : gather ss results l = .ok (inputs,d)) :
    inputs.length = ss.length := by
  induction ss generalizing results l inputs with
  | nil => cases results <;> cases ok; rfl
  | cons s ss ih =>
    cases results with
    | nil => cases ok
    | cons x xs =>
      obtain ⟨events,status⟩ := x
      cases status with
      | error => cases ok
      | ok rows =>
        rw [gather] at ok
        cases eq : gather ss xs (l.join s.ty.accepted.outcome) with
        | error => rw [eq] at ok; cases ok
        | ok pair =>
          obtain ⟨more,last⟩ := pair
          rw [eq] at ok
          cases ok
          exact congrArg Nat.succ (ih _ _ _ eq)

theorem live_progress (r sources inputs l)
    (checked : check r.program (some r.context) = .ok ())
    (prepared : prepareSources r.program r.context r.live = some sources)
    (gathered : gather r.program.sources sources bottom = .ok (inputs,l)) :
    prefixContract r inputs.toArray 0 r.program.plans l (evaluatedPrefix r sources) := by
  rw [evaluatedPrefix,gathered]
  apply run_progress _ _ _ _ _ checked
  · simpa using gather_length _ _ _ _ _ gathered
  · intro j pair h
    exact .inr (gathered_admission _ _ _ _ _ _ _ _ prepared gathered j pair (by simpa using h))
  · simp [typedBags,bagsSatisfy]
  · simp

end DanaCore
