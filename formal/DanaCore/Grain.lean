import DanaCore.Eval
import DanaCore.History

namespace DanaCore

def boundedFrame (b : AnnotatedBag) (j ns os a width) :=
  ∀ r ∈ b.rows.zipIdx, ∀ u,
    multiplicity u (materialized j b.deps (Agg.measureArg a))
      ((actualFrame b.ty ns os b.rows r width).filter (usesInput b.ty a)) ≤ 1

def boundedWindow (b : AnnotatedBag) (j : Nat) (ns : List String) (os : List Order) : Win → Prop
  | .runningSum e => boundedFrame b j ns os (.sum e) none
  | .rollingMean e k => boundedFrame b j ns os (.mean e) (some k)
  | .lag _ | .lead _ | .rank | .rowNumber => True

theorem checked_window {b : AnnotatedBag} (good : b.good) (j ns os w)
    (ok : Win.allowed b.ty w) : boundedWindow b j ns os w := by
  cases w <;> try trivial
  all_goals
    simp [Win.allowed,Win.arg] at ok
    intro r member u
  case runningSum e =>
    exact frame_bound (t := b.ty) good.1 good.2 j ns os (.sum e) (Agg.sum e).output (by
      unfold Agg.checkedType
      simp [Agg.arg,ok.1,ok.2]) rfl r none u
  case rollingMean e k =>
    exact frame_bound (t := b.ty) good.1 good.2 j ns os (.mean e) (Agg.mean e).output (by
      unfold Agg.checkedType
      simp [Agg.arg,ok.1,ok.2.2]) rfl r (some k) u

def reductionsBounded (p : Program) (bags : Array Rows) (h : History) :=
  (∀ (i : Nat) t j ns aggs, p.plans[i]? = some ⟨t,.summarize j ns aggs⟩ → j < bags.size →
    ∀ x ∈ aggs, x.2.sensitive → ∀ g ∈ indexedPartitions (h j).ty.names ns (h j).rows, ∀ u,
      multiplicity u (contributes (usesInput (h j).ty x.2) (materialized j (h j).deps x.2.measureArg)) g.2 ≤ 1) ∧
  (∀ (i : Nat) t j ns os ws, p.plans[i]? = some ⟨t,.window j ns os ws⟩ → j < bags.size →
    ∀ x ∈ ws, boundedWindow (h j) j ns os x.2)

theorem evaluated_parent {p inputs bags h i j t} (valid : validHistory p inputs bags h)
    (lt : j < bags.size) (prior : priorTy p i j = .ok t) : (h j).ty = t ∧ (h j).good := by
  obtain ⟨_,v⟩ := valid j _ (Array.getElem?_eq_getElem lt)
  obtain ⟨q,plan,eq⟩ := v.plan
  unfold priorTy at prior
  rw [List.getElem?_take,plan] at prior
  split at prior <;> try contradiction
  rename_i e
  split at e <;> try contradiction
  cases e
  cases prior
  exact ⟨eq.symm,v.good⟩

theorem checked_reductions {p ctx inputs bags h} (checked : check p ctx = .ok ())
    (valid : validHistory p inputs bags h) : reductionsBounded p bags h := by
  constructor
  · intro i t j ns aggs plan lt x hx sensitive g hg u
    obtain ⟨_,_,raw,_⟩ := inferred_raw (checked_at checked plan)
    simp only [inferRaw] at raw
    obtain ⟨_,prior,raw⟩ := ok_bind raw
    obtain ⟨rfl,good⟩ := evaluated_parent valid lt prior
    unfold summaryType at raw
    obtain ⟨_,_,raw⟩ := ok_bind raw
    obtain ⟨_,_,raw⟩ := ok_bind raw
    obtain ⟨_,_,raw⟩ := ok_bind raw
    obtain ⟨_,allowed,_⟩ := ok_bind raw
    simp [require] at allowed
    have ok := allowed x.1 x.2 hx
    cases eq : x.2.checkedType (h j).ty <;> rw [eq] at ok <;> try contradiction
    exact group_bound (t := (h j).ty) good.1 good.2 j ns x.2 _ eq sensitive g hg u
  · intro i t j ns os ws plan lt x hx
    obtain ⟨_,_,raw,_⟩ := inferred_raw (checked_at checked plan)
    simp only [inferRaw] at raw
    obtain ⟨_,prior,raw⟩ := ok_bind raw
    obtain ⟨rfl,good⟩ := evaluated_parent valid lt prior
    unfold windowType at raw
    obtain ⟨_,_,raw⟩ := ok_bind raw
    obtain ⟨_,_,raw⟩ := ok_bind raw
    obtain ⟨_,_,raw⟩ := ok_bind raw
    obtain ⟨_,allowed,_⟩ := ok_bind raw
    simp [require] at allowed
    exact checked_window good j ns os x.2 (allowed x.1 x.2 hx)

def semanticGrain (p : Program) (inputs : Array (Rows × Rows)) (env : Environment)
    (needed : Option (List Nat)) (bags : Array Rows) :=
  (∃ h, Traced p inputs env needed bags h) ∧
  (∀ (i : Nat) (q : Plan) (rows : Rows), p.plans[i]? = some q → bags[i]? = some rows →
    (q.ty.grain.singleton → rows.length ≤ 1) ∧
    ∀ k ∈ q.ty.grain.keys, ∀ a b : Fin rows.length,
      project q.ty.names k rows[a] = project q.ty.names k rows[b] → a = b) ∧
  ∀ h, Traced p inputs env needed bags h → validHistory p inputs bags h ∧ reductionsBounded p bags h

theorem traced_grain {p ctx inputs env needed bags} (checked : check p ctx = .ok ())
    (admitted : admittedInputs p inputs) (existsTrace : ∃ h, Traced p inputs env needed bags h) :
    semanticGrain p inputs env needed bags := by
  obtain ⟨h,trace⟩ := existsTrace
  have valid := history_valid checked admitted trace
  refine ⟨⟨h,trace⟩,indexed_keys (history_keys valid),?_⟩
  intro other run
  have all := history_valid checked admitted run
  exact ⟨all,checked_reductions checked all⟩

theorem grain_soundness (r : Request) (checked : check r.program (some r.context) = .ok ()) :
    (∀ sources, prepareSources r.program r.live = some sources →
      semanticGrain r.program
        (match gather r.program.sources sources bottom with
         | .error _ => #[]
         | .ok (inputs,_) => inputs.toArray)
        r.live none (evaluatedPrefix r sources).bags) ∧
    (∀ t (env : Environment) l (inputs : List (Rows × Rows)), (testSources t 0 r.program.sources env.inputs l).2 = .ok inputs →
      semanticGrain r.program inputs.toArray env (some (reachable r.program t))
        (testPrefix r.program env inputs.toArray (reachable r.program t) r.program.plans #[]
          (testSources t 0 r.program.sources env.inputs l).1).bags) := by
  constructor
  · intro sources prepared
    unfold evaluatedPrefix
    cases gathered : gather r.program.sources sources bottom with
    | error => exact traced_grain checked (by simp [admittedInputs]) ⟨_,.start⟩
    | ok pair =>
      obtain ⟨inputs,l⟩ := pair
      apply traced_grain checked _ (live_history r inputs.toArray l)
      intro j rows lookup
      exact .inr (gathered_admission _ _ _ _ _ _ _ prepared gathered j rows (by simpa using lookup))
  · intro t env l inputs prepared
    apply traced_grain checked _ (fixture_history _ _ _ _ _ _ _ ⟨_,.start⟩ (by simp))
    intro j rows lookup
    exact fixture_admission _ _ _ _ _ _ prepared j rows (by simpa using lookup)

end DanaCore
