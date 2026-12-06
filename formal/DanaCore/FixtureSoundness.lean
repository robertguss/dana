import DanaCore.ExecutionSoundness

namespace DanaCore

def framed (ss : List Source) (inputs : List (Rows × Rows)) :=
  ∀ (j : Nat) pair, inputs[j]? = some pair →
    pair = ([],[]) ∨ ∃ s records, ss[j]? = some s ∧ admitRows s records = .ok pair

theorem framed_cons {s ss x xs} (head : x = ([],[]) ∨ ∃ records, admitRows s records = .ok x)
    (tail : framed ss xs) : framed (s::ss) (x::xs) := by
  intro j pair found
  cases j with
  | zero =>
    cases found
    rcases head with h|⟨records,h⟩
    · exact .inl h
    · exact .inr ⟨s,records,rfl,h⟩
  | succ j => exact tail j pair found

theorem fixture_admission (ctx t i ss xs l inputs)
    (ok : (testSources ctx t i ss xs l).2.2 = .ok inputs) : framed ss inputs := by
  induction ss generalizing i xs l inputs with
  | nil =>
    simp [testSources] at ok
    split at ok <;> cases ok
    simp [framed]
  | cons s ss ih =>
    rw [testSources] at ok
    split at ok
    · simp only [Except.map] at ok
      split at ok <;> try contradiction
      rename_i eq
      cases ok
      exact framed_cons (.inl rfl) (ih _ _ _ _ eq)
    · repeat split at ok <;> try contradiction
      rename_i source
      simp only [Except.map] at ok
      split at ok <;> try contradiction
      rename_i eq
      cases ok
      exact framed_cons (.inr (source_admitted _ _ _ _ _ _ source)) (ih _ _ _ _ eq)

theorem invariant_push {p bags q rows inv} (prior : bagsSatisfy p bags inv)
    (lookup : p.plans[bags.size]? = some q) (typed : inv bags.size q rows) :
    bagsSatisfy p (bags.push rows) inv := by
  intro i xs found
  by_cases lt : i < bags.size
  · rw [Array.getElem?_push_lt lt] at found
    exact prior i xs (by rwa [Array.getElem?_eq_getElem lt])
  have bound := (Array.getElem?_eq_some_iff.mp found).choose
  simp at bound
  have idx : i = bags.size := by omega
  subst i
  simp at found
  subst xs
  exact ⟨q,lookup,typed⟩

theorem typed_push {p bags q rows} (prior : typedBags p bags)
    (lookup : p.plans[bags.size]? = some q) (typed : typedBag q.ty rows) :
    typedBags p (bags.push rows) := invariant_push prior lookup typed

theorem fixture_step (p ctx env inputs bags q rows)
    (checked : check p ctx = .ok ()) (admitted : admittedInputs p inputs)
    (prior : typedBags p bags) (inferred : inferPlan p bags.size q.op ctx = .ok q.ty)
    (run : testStep p env inputs bags q = .ok rows) : typedBag q.ty rows := by
  have parents := parents_typed rfl prior
  unfold testStep at run
  split at run
  · rename_i j op
    rw [op] at inferred
    obtain ⟨unique,u,raw,fields⟩ := inferred_raw inferred
    obtain ⟨t,h,types⟩ := shuffle_fields _ _ _ _ _ raw
    obtain ⟨_,xs,_,_,lookup,_,typed⟩ := parents j t h
    rw [lookup] at run
    cases run
    exact ⟨unique,fun x hx => aligned_relabel (typed x hx) (by rw [fields,types])⟩
  · exact checked_step _ _ _ _ _ _ _ _ _ checked admitted parents inferred run

theorem fixture_induction (p ctx env inputs needed remaining bags l inv)
    (checked : check p ctx = .ok ())
    (empty : ∀ i q, inferPlan p i q.op ctx = .ok q.ty → inv i q [])
    (step : ∀ bags q rows, bagsSatisfy p bags inv →
      inferPlan p bags.size q.op ctx = .ok q.ty →
      testStep p env inputs bags q = .ok rows → inv bags.size q rows)
    (prior : bagsSatisfy p bags inv) (suffix : p.plans.drop bags.size = remaining) :
    bagsSatisfy p (testPrefix p env inputs needed remaining bags l).bags inv := by
  induction remaining generalizing bags l with
  | nil => exact prior
  | cons q qs ih =>
    have lookup : p.plans[bags.size]? = some q := by
      simpa using congrArg List.head? suffix
    have mem : (q,bags.size) ∈ p.plans.zipIdx := by
      simp [List.mem_zipIdx_iff_le_and_getElem?_sub,lookup]
    have inferred := (graph_checked checked).2 _ mem
    have tail : p.plans.drop (bags.size + 1) = qs := by
      rw [← List.drop_drop,suffix]
      rfl
    rw [testPrefix]
    split
    · exact ih _ _ (invariant_push prior lookup (empty _ _ inferred)) (by simpa using tail)
    simp only
    split
    · exact prior
    rename_i rows ok
    exact ih _ _ (invariant_push prior lookup (step _ _ _ prior inferred ok))
      (by simpa using tail)

theorem fixture_prefix (p ctx env inputs needed remaining bags l)
    (checked : check p ctx = .ok ()) (admitted : admittedInputs p inputs)
    (prior : typedBags p bags) (suffix : p.plans.drop bags.size = remaining) :
    typedBags p (testPrefix p env inputs needed remaining bags l).bags := by
  exact fixture_induction _ _ _ _ _ _ _ _ _ checked
    (fun _ _ h => ⟨(inferred_raw h).1,by simp⟩)
    (fun _ _ _ => fixture_step _ _ _ _ _ _ _ checked admitted) prior suffix

theorem offline_schema (p ctx t env l inputs)
    (checked : check p (some ctx) = .ok ())
    (prepared : (testSources ctx t 0 p.sources env.inputs l).2.2 = .ok inputs) :
    typedBags p (testPrefix p env inputs.toArray (reachable p t) p.plans #[] (testSources ctx t 0 p.sources env.inputs l).2.1).bags := by
  apply fixture_prefix _ _ _ _ _ _ _ _ checked
  · intro j pair h
    exact fixture_admission _ _ _ _ _ _ _ prepared j pair (by simpa using h)
  · simp [typedBags,bagsSatisfy]
  · simp

end DanaCore
