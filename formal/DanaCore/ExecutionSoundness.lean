import DanaCore.ColumnSoundness

namespace DanaCore

def admittedInputs (p : Program) (inputs : Array (Rows × Rows)) :=
  ∀ (j : Nat) pair, inputs[j]? = some pair →
    pair = ([],[]) ∨ ∃ s records, p.sources[j]? = some s ∧ admitRows s records = .ok pair

theorem read_schema (p ctx i t j arm inputs bags perms macs rows)
    (checked : check p ctx = .ok ()) (admitted : admittedInputs p inputs)
    (inferred : inferPlan p i (.read j arm) ctx = .ok t)
    (run : evalPlan p i ⟨t,.read j arm⟩ inputs bags perms macs = .ok rows) : typedBag t rows := by
  refine ⟨(inferred_raw inferred).1,?_⟩
  simp only [evalPlan] at run
  cases input : inputs[j]? with
  | none => rw [input] at run; cases run
  | some pair =>
    obtain ⟨good,bad⟩ := pair
    rw [input] at run
    cases run
    rcases admitted j _ input with empty|⟨s,records,src,ok⟩
    · cases empty; simp
    have member : (s,j) ∈ p.sources.zipIdx := by
      simp [List.mem_zipIdx_iff_le_and_getElem?_sub,src]
    obtain ⟨accepted,rejected⟩ := checked_admission checked member ok
    have ty := read_type p i ctx j arm t s src inferred
    split at ty <;> rename_i cond
    · rw [ite_eq_left cond,ty]
      exact accepted
    · obtain ⟨b,h,eq⟩ := ty
      rw [ite_eq_right cond,eq]
      exact rejected b h

theorem checked_step (p ctx i q inputs bags perms macs rows)
    (checked : check p ctx = .ok ()) (admitted : admittedInputs p inputs)
    (prior : typedParents p i bags)
    (inferred : inferPlan p i q.op ctx = .ok q.ty)
    (run : evalPlan p i q inputs bags perms macs = .ok rows) : typedBag q.ty rows := by
  obtain ⟨t,op⟩ := q
  cases op
  case read => exact read_schema _ _ _ _ _ _ _ _ _ _ _ checked admitted inferred run
  all_goals refine schema_step ?_ prior inferred run
  case «where» => apply filter_preserves
  case select => apply select_preserves
  case drop => apply drop_preserves
  case rename => apply rename_preserves
  case derive => apply derive_preserves
  case sort => apply sort_preserves
  case limit => apply limit_preserves
  case distinct => apply distinct_preserves
  case dedupe => apply dedupe_preserves
  case join => apply join_preserves
  case union => apply union_preserves
  case summarize => apply summary_preserves
  case window => apply window_preserves
  case wider => apply wider_preserves
  case longer => apply longer_preserves
  case redact => apply redact_preserves
  case pseudonymize => apply pseudo_preserves
  case groups => apply groups_preserve
  case cells => apply cells_preserve
  case shuffle => apply shuffle_preserves
  case declassify => apply declassify_preserves

def typedBags (p : Program) (bags : Array Rows) :=
  bagsSatisfy p bags (fun _ q => typedBag q.ty)

theorem live_prefix_schema (r sources)
    (checked : check r.program (some r.context) = .ok ())
    (prepared : prepareSources r.program r.context r.live = some sources) :
    typedBags r.program (evaluatedPrefix r sources).bags := by
  unfold evaluatedPrefix
  split
  · simp [typedBags,bagsSatisfy]
  rename_i inputs outcome gathered
  have admitted : admittedInputs r.program inputs.toArray := by
    intro j pair h
    rw [List.getElem?_toArray] at h
    exact .inr (gathered_admission _ _ _ _ _ _ _ _ prepared gathered j pair h)
  apply graph_induction _ _ _ _ checked
  intro i q bags rows _ inferred _ size prior run
  exact checked_step _ _ _ _ _ _ _ _ _ checked admitted (parents_typed size prior) inferred run

theorem sink_plan {p s ctx} (ok : verifySink p s ctx = .ok ()) :
    p.plans[s.plan]?.map Plan.ty = some s.ty.input := by
  unfold verifySink at ok
  obtain ⟨_,h,_⟩ := ok_bind ok
  simp only [require,Bool.and_eq_true,beq_iff_eq] at h
  split at h <;> try contradiction
  rename_i valid
  exact valid.1.2

def intentSchema (p : Program) (x : Intent) :=
  ∃ s, p.sinks[x.sink]? = some s ∧
    (∀ r ∈ x.rows, rowConforms s.ty.input r) ∧
    (∀ db table keys, s.ty.destination = .dbUpsert db table keys →
      (x.rows.map (project s.ty.input.names keys)).Nodup)

theorem checked_intent {p ctx bags s rows i x}
    (checked : check p (some ctx) = .ok ()) (typed : typedBags p bags)
    (found : p.sinks[i]? = some s) (lookup : bags[s.plan]? = some rows)
    (made : makeIntent i s rows = .ok x) : intentSchema p x := by
  have eq := sink_plan (checked_sink checked s (List.mem_of_getElem? found)).1
  obtain ⟨q,h,_,valid⟩ := typed _ _ lookup
  rw [h] at eq
  have same := Option.some.inj eq
  rw [same] at valid
  exact ⟨s,by rwa [intent_index made],intent_sound _ _ _ _ valid made⟩

def resultSchema (p : Program) : Result → Prop
  | .error _ _ => True
  | .ok bags _ intents _ =>
    (∀ pair ∈ bags, ∃ q, p.plans[pair.1]? = some q ∧ typedBag q.ty pair.2) ∧
    (∀ x ∈ intents, intentSchema p x)

theorem execution_schema (r) (checked : check r.program (some r.context) = .ok ()) :
    resultSchema r.program (execute r).result := by
  simp only [execute,checked]
  split
  · exact True.intro
  split
  · exact True.intro
  rename_i sources prepared
  have typed := live_prefix_schema r sources checked prepared
  simp only [finish,materialize]
  generalize eq : evaluatedPrefix r sources = executed at *
  obtain ⟨bags,status⟩ := executed
  cases status with
  | error e => cases e; exact True.intro
  | ok l =>
    simp only [Except.map]
    split
    · exact True.intro
    rename_i intents d ok
    split
    · exact True.intro
    constructor
    · intro pair mem
      obtain ⟨⟨rows,i⟩,hm,rfl⟩ := List.mem_map.mp mem
      have h : bags[i]? = some rows := by
        simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hm).2
      exact typed _ _ h
    · intro x mem
      obtain ⟨j,s,rows,found,_,lookup,made⟩ := staged ok x mem
      simp only [Nat.zero_add] at made
      exact checked_intent checked typed found lookup made

end DanaCore
