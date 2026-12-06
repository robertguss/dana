import DanaCore.LowInputs
import DanaCore.Releases
import DanaCore.Shuffle

namespace DanaCore

theorem plans_depend_on_prepared (p ctx tests a b inputs remaining bags l)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    runPlans ⟨p,ctx,a,tests⟩ inputs remaining bags l =
      runPlans ⟨p,ctx,b,tests⟩ inputs remaining bags l := by
  induction remaining generalizing bags l with
  | nil => rfl
  | cons q qs ih =>
    simp only [runPlans,perms,macs]
    split
    · rfl
    · exact ih _ _

theorem same_prefix (p ctx tests a b sources)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    evaluatedPrefix ⟨p,ctx,a,tests⟩ sources = evaluatedPrefix ⟨p,ctx,b,tests⟩ sources := by
  simp only [evaluatedPrefix]
  split
  · rfl
  · exact plans_depend_on_prepared _ _ _ _ _ _ _ _ _ perms macs

theorem same_preparation (p ctx tests a b sources)
    (left : prepareSources p ctx a = some sources) (right : prepareSources p ctx b = some sources)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    execute ⟨p,ctx,a,tests⟩ = execute ⟨p,ctx,b,tests⟩ := by
  have same := same_prefix p ctx tests a b sources perms macs
  simp only [execute,left,right,finish,materialize,same]

theorem observer_noninterference (handle L p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (same : lowInputs L p.sources a.inputs b.inputs)
    (perms : a.permutations = b.permutations) (macs : a.macs = b.macs) :
    observe handle L p (execute ⟨p,ctx,a,tests⟩) = observe handle L p (execute ⟨p,ctx,b,tests⟩) := by
  cases visible : (jobOutcome p).within L with
  | false => exact protected_transcript _ _ _ _ _ _ _ _ _ left right (low_metadata same) visible
  | true =>
    have eq := public_preparation _ _ _ _ _ _ _ _ (job_sources checked visible) same left right
    subst y
    rw [same_preparation _ _ _ _ _ _ left right perms macs]

abbrev DrawKey := Nat × Nat

def Schedule (keys : List DrawKey) := (key : {k // k ∈ keys}) → draws key.val.2

def permutationsFor {keys} (d : Schedule keys) : List Permutation :=
  keys.attach.map fun k => (k.val.1,k.val.2,(d k).val)

def sampled (handle L p ctx tests) (env : Environment) {keys} (d : Schedule keys) :=
  observe handle L p (execute ⟨p,ctx,{env with permutations := permutationsFor d},tests⟩)

def uniformEquivalent {α β : Type} (f g : α → β) :=
  ∃ forward backward : α → α, (∀ x, backward (forward x) = x) ∧
    (∀ y, forward (backward y) = y) ∧ ∀ x, f x = g (forward x)

theorem transcript_independence (handle L p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (same : lowInputs L p.sources a.inputs b.inputs) (macs : a.macs = b.macs) :
    (a.permutations = b.permutations →
      observe handle L p (execute ⟨p,ctx,a,tests⟩) = observe handle L p (execute ⟨p,ctx,b,tests⟩)) ∧
    (∀ keys, uniformEquivalent (sampled handle L p ctx tests a (keys := keys))
      (sampled handle L p ctx tests b)) := by
  refine ⟨fun perms => observer_noninterference _ _ _ _ _ _ _ _ _ checked left right same perms macs,?_⟩
  intro keys
  refine ⟨id,id,fun _ => rfl,fun _ => rfl,?_⟩
  intro d
  exact observer_noninterference handle L p ctx tests
    {a with permutations := permutationsFor d} {b with permutations := permutationsFor d}
    x y checked left right same rfl macs

end DanaCore

namespace DanaCore

def jointView (handle L r) :=
  (observe handle L r.program (execute r),releaseViews handle L r)

theorem confidentiality (handle L p ctx tests a b x y)
    (checked : check p (some ctx) = .ok ())
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (same : lowInputs L p.sources a.inputs b.inputs) (macs : a.macs = b.macs) :
    (a.permutations = b.permutations →
      releaseTrace L ⟨p,ctx,a,tests⟩ = releaseTrace L ⟨p,ctx,b,tests⟩ →
      jointView handle L ⟨p,ctx,a,tests⟩ = jointView handle L ⟨p,ctx,b,tests⟩) ∧
    (∀ keys, uniformEquivalent (sampled handle L p ctx tests a (keys := keys))
      (sampled handle L p ctx tests b)) ∧
    (∀ keys, uniformEquivalent
        (fun d : Schedule keys => releaseTrace L ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩)
        (fun d : Schedule keys => releaseTrace L ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩) →
      uniformEquivalent
        (fun d : Schedule keys => jointView handle L ⟨p,ctx,{a with permutations := permutationsFor d},tests⟩)
        (fun d : Schedule keys => jointView handle L ⟨p,ctx,{b with permutations := permutationsFor d},tests⟩)) := by
  obtain ⟨fixed,uniform⟩ := transcript_independence handle L p ctx tests a b x y checked left right same macs
  refine ⟨?_,uniform,?_⟩
  · intro perms released
    unfold jointView
    rw [fixed perms,release_rendering,release_rendering,released]
  intro keys released
  cases visible : (jobOutcome p).within L with
  | false =>
    obtain ⟨f,g,inv,rev,paired⟩ := released
    refine ⟨f,g,inv,rev,fun d => ?_⟩
    have obs := protected_transcript handle L p ctx tests
      {a with permutations := permutationsFor d} {b with permutations := permutationsFor (f d)}
      x y left right (low_metadata same) visible
    have eq := paired d
    dsimp only [jointView] at eq ⊢
    rw [obs,release_rendering,release_rendering,eq]
  | true =>
    have eq := public_preparation _ _ _ _ _ _ _ _ (job_sources checked visible) same left right
    subst y
    refine ⟨id,id,fun _ => rfl,fun _ => rfl,fun d => ?_⟩
    let a' := {a with permutations := permutationsFor d}
    let b' := {b with permutations := permutationsFor d}
    have obs := observer_noninterference handle L p ctx tests a' b' x x checked left right same rfl macs
    have trace := same_releases L p ctx tests a' b' x left right (same_prefix _ _ _ _ _ _ rfl macs)
    change jointView handle L ⟨p,ctx,a',tests⟩ = jointView handle L ⟨p,ctx,b',tests⟩
    unfold jointView
    rw [obs,release_rendering,release_rendering,trace]

end DanaCore
