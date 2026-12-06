import DanaCore.SuppressionKeys
import DanaCore.FixtureSoundness

namespace DanaCore

def keyedBags (p : Program) (bags : Array Rows) :=
  bagsSatisfy p bags (fun _ q => keyBag q.ty)

theorem keyed_typed {p bags} (valid : keyedBags p bags) : typedBags p bags := by
  intro i xs h
  obtain ⟨q,found,typed,_⟩ := valid i xs h
  exact ⟨q,found,typed⟩

theorem keyed_parents {p bags} (valid : keyedBags p bags) : keyParents p bags.size bags := by
  intro j t h
  obtain ⟨q,xs,found,rfl,hx,typed⟩ := parents_typed rfl (keyed_typed valid) j t h
  obtain ⟨_,eq,proof⟩ := valid j xs hx
  rw [found] at eq
  cases eq
  exact ⟨q,xs,found,rfl,hx,proof⟩

theorem normalized_keys {p i op ctx t inputs bags perms macs ys}
    (rule : preservesKeys op) (checked : check p ctx = .ok ()) (prior : keyParents p i bags)
    (typed : typedBag t ys) (inferred : inferPlan p i op ctx = .ok t)
    (run : evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys) :
    grainHolds t.names t.grain ys := by
  unfold inferPlan at inferred
  obtain ⟨u,h,inferred⟩ := ok_bind inferred
  obtain ⟨_,_,inferred⟩ := ok_bind inferred
  cases inferred
  have same : evalPlan p i ⟨u,op⟩ inputs bags perms macs = .ok ys :=
    (eval_fields (q := ⟨{u with grain := normalize u.grain},op⟩) (t := u) rfl).trans run
  exact normalize_sound (fun x hx => row_width (t := u) (typed.2 x hx))
    (rule _ _ _ _ _ _ _ _ _ checked prior typed h same)

theorem checked_keys (p ctx q inputs bags perms macs rows)
    (checked : check p ctx = .ok ()) (admitted : admittedInputs p inputs)
    (prior : keyedBags p bags)
    (inferred : inferPlan p bags.size q.op ctx = .ok q.ty)
    (run : evalPlan p bags.size q inputs bags perms macs = .ok rows) : keyBag q.ty rows := by
  have typed := checked_step _ _ _ _ _ _ _ _ _ checked admitted
    (parents_typed rfl (keyed_typed prior)) inferred run
  refine ⟨typed,?_⟩
  obtain ⟨t,op⟩ := q
  cases op
  case read => exact (read_sound _ _ _ _ _ _ _ _ _ _ _ checked admitted inferred run).2
  all_goals refine normalized_keys ?_ checked (keyed_parents prior) typed inferred run
  case «where» => apply where_keys
  case select => apply select_keys
  case drop => apply drop_keys
  case rename => apply rename_keys
  case derive => apply derive_keys
  case sort => apply sort_keys
  case limit => apply limit_keys
  case distinct => apply distinct_keys
  case dedupe => apply dedupe_keys
  case join => apply join_keys
  case union => apply union_keys
  case summarize => apply summary_keys
  case window => apply window_keys
  case wider => apply wider_keys
  case longer => apply longer_keys
  case redact => apply redact_keys
  case pseudonymize => apply pseudo_keys
  case groups => apply groups_keys
  case cells => apply cells_keys
  case shuffle => apply shuffle_keys
  case declassify => apply declassify_keys

theorem live_keys (r sources)
    (checked : check r.program (some r.context) = .ok ())
    (prepared : prepareSources r.program r.context r.live = some sources) :
    keyedBags r.program (evaluatedPrefix r sources).bags := by
  unfold evaluatedPrefix
  split
  · simp [keyedBags,bagsSatisfy]
  rename_i inputs outcome gathered
  have admitted : admittedInputs r.program inputs.toArray := by
    intro j pair h
    exact .inr (gathered_admission _ _ _ _ _ _ _ _ prepared gathered j pair (by simpa using h))
  apply graph_induction _ _ _ _ checked
  intro i q bags rows _ inferred _ size prior run
  subst i
  exact checked_keys _ _ _ _ _ _ _ _ checked admitted prior inferred run

def fixtureDraws (env : Environment) (i : Nat) (q : Plan) (rows : Rows) :=
  match q.op with
  | .shuffle _ => [(i,rows.length,List.range rows.length)]
  | _ => env.permutations

theorem test_execution {p env inputs bags q rows}
    (run : testStep p env inputs bags q = .ok rows) :
    evalPlan p bags.size q inputs bags (fixtureDraws env bags.size q rows) env.macs = .ok rows := by
  obtain ⟨t,op⟩ := q
  unfold testStep at run
  split at run
  · rename_i j eq
    change op = .shuffle j at eq
    subst op
    cases h : bags[j]? <;> rw [h] at run <;> cases run
    have sorted : (List.range rows.length).mergeSort = List.range rows.length :=
      sorted_draw ⟨_,List.Perm.refl _⟩
    simp only [evalPlan,h]
    change shuffleRows bags.size rows _ = _
    simp [fixtureDraws,shuffleRows,sorted,range_lookup]
  · rename_i other
    simpa only [fixtureDraws,other] using run

theorem offline_keys (p ctx t env l inputs)
    (checked : check p (some ctx) = .ok ())
    (prepared : (testSources ctx t 0 p.sources env.inputs l).2.2 = .ok inputs) :
    keyedBags p (testPrefix p env inputs.toArray (reachable p t) p.plans #[]
      (testSources ctx t 0 p.sources env.inputs l).2.1).bags := by
  have admitted : admittedInputs p inputs.toArray := by
    intro j pair h
    exact fixture_admission _ _ _ _ _ _ _ prepared j pair (by simpa using h)
  apply fixture_induction _ _ _ _ _ _ _ _ _ checked
  · intro i q h
    exact ⟨⟨(inferred_raw h).1,by simp⟩,by simp [grainHolds,keyUnique]⟩
  · intro bags q rows prior inferred run
    have ok := test_execution run
    exact checked_keys _ _ _ _ _ _ _ _ checked admitted prior inferred ok
  · simp [bagsSatisfy]
  · simp

theorem indexed_keys {p bags} (valid : keyedBags p bags) (i : Nat) (q : Plan) (rows : Rows)
    (plan : p.plans[i]? = some q) (lookup : bags[i]? = some rows) :
    (q.ty.grain.singleton → rows.length ≤ 1) ∧
      ∀ k ∈ q.ty.grain.keys, ∀ a b : Fin rows.length,
        project q.ty.names k rows[a] = project q.ty.names k rows[b] → a = b := by
  obtain ⟨_,eq,_,small,keys⟩ := valid i rows lookup
  rw [plan] at eq
  cases eq
  exact ⟨small,fun k h => indexed_unique (keys k h)⟩

end DanaCore
