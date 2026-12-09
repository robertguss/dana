import DanaCore.Transfer

namespace DanaCore

abbrev History := Nat → AnnotatedBag

def blank : History := fun _ => ⟨⟨[],bottom,bottom,⟨[],false⟩,bottom⟩,[],emptyDeps⟩

def extend (h : History) (i : Nat) (b : AnnotatedBag) : History :=
  fun j => if j = i then b else h j

def historyDraws (env : Environment) (needed : Option (List Nat)) (i : Nat) (q : Plan) (rows : Rows) :=
  if needed.isSome then fixtureDraws env i q rows else env.permutations

inductive Traced (p : Program) (inputs : Array (Rows × Rows)) (env : Environment)
    (needed : Option (List Nat)) : Array Rows → History → Prop where
  | start : Traced p inputs env needed #[] blank
  | skip {bags h q} : Traced p inputs env needed bags h → p.plans[bags.size]? = some q →
      needed.any (fun ns => !ns.contains bags.size) →
      Traced p inputs env needed (bags.push []) (extend h bags.size ⟨q.ty,[],emptyDeps⟩)
  | step {bags h q rows} : Traced p inputs env needed bags h → p.plans[bags.size]? = some q →
      needed.all (·.contains bags.size) →
      evalPlan p bags.size q inputs bags (historyDraws env needed bags.size q rows) env.macs = .ok rows →
      Traced p inputs env needed (bags.push rows)
        (extend h bags.size ⟨q.ty,rows,planDeps p bags.size q.op (historyDraws env needed bags.size q rows) h⟩)

def validHistory (p : Program) (inputs : Array (Rows × Rows)) (bags : Array Rows) (h : History) :=
  ∀ i rows, bags[i]? = some rows → (h i).rows = rows ∧ ValidBag p inputs i (h i)

theorem valid_extend {p inputs bags h b} (prior : validHistory p inputs bags h)
    (next : ValidBag p inputs bags.size b) :
    validHistory p inputs (bags.push b.rows) (extend h bags.size b) := by
  intro i rows found
  by_cases lt : i < bags.size
  · rw [Array.getElem?_push_lt lt] at found
    rw [extend,ite_eq_right (Nat.ne_of_lt lt)]
    exact prior i rows (by rwa [Array.getElem?_eq_getElem lt])
  have bound := (Array.getElem?_eq_some_iff.mp found).choose
  simp at bound
  have eq : i = bags.size := by omega
  subst i
  simp at found
  subst rows
  exact by simp [extend,next]

theorem history_keys {p inputs bags h} (valid : validHistory p inputs bags h) : keyedBags p bags := by
  intro i rows found
  obtain ⟨rfl,v⟩ := valid i rows found
  obtain ⟨q,plan,eq⟩ := v.plan
  exact ⟨q,plan,by dsimp only; rw [eq]; exact v.keys⟩

theorem history_parents {p inputs bags h} (valid : validHistory p inputs bags h) :
    lineageParents p inputs bags.size bags h := by
  intro j t prior
  obtain ⟨q,rows,plan,rfl,lookup,_⟩ := keyed_parents (history_keys valid) j t prior
  obtain ⟨rfl,v⟩ := valid j rows lookup
  obtain ⟨_,found,eq⟩ := v.plan
  rw [plan] at found
  cases found
  exact ⟨q,plan,rfl,eq.symm,lookup,v⟩

theorem checked_at {p ctx i q} (checked : check p ctx = .ok ()) (plan : p.plans[i]? = some q) :
    inferPlan p i q.op ctx = .ok q.ty :=
  (graph_checked checked).2 (q,i) (by simp [List.mem_zipIdx_iff_le_and_getElem?_sub,plan])

theorem history_valid {p ctx inputs env needed bags h}
    (checked : check p ctx = .ok ()) (admitted : admittedInputs p inputs)
    (trace : Traced p inputs env needed bags h) : validHistory p inputs bags h := by
  induction trace with
  | start => simp [validHistory]
  | @skip bags h q _ plan _ ih =>
    apply valid_extend (b := ⟨q.ty,[],emptyDeps⟩) ih
    refine ⟨⟨_,plan,rfl⟩,⟨⟨(inferred_raw (checked_at checked plan)).1,by simp⟩,
      by simp [grainHolds,keyUnique]⟩,?_,?_,?_⟩
    · exact ⟨by simp [currentFields,carries,multiplicity],by simp [alignedFields]⟩
    · exact ⟨fun _ _ _ _ => False,by simp [streamSpec]⟩
    · intro d fuel n key origKey _
      constructor <;> simp
  | step _ plan _ run ih =>
    have inferred := checked_at checked plan
    have keys := checked_keys _ _ _ _ _ _ _ _ checked admitted (history_keys ih) inferred run
    exact valid_extend ih (transfer checked plan (history_parents ih) keys inferred run)

theorem live_history (r inputs l) :
    ∃ h, Traced r.program inputs r.live none (runPlans r inputs r.program.plans #[] l).bags h := by
  obtain ⟨done,rest,eq,built,_⟩ := prefix_built r inputs r.program.plans #[] l [] .start
  simp only [List.nil_append] at built
  suffices ∀ ds bs, Built r inputs ds bs → ∀ tail, r.program.plans = ds ++ tail →
      ∃ h, Traced r.program inputs r.live none bs h from this done _ built rest eq
  intro ds bs b
  induction b with
  | start => exact fun _ _ => ⟨_,.start⟩
  | @step ds bs q rows before run ih =>
    intro tail eq
    obtain ⟨_,prior⟩ := ih (q::tail) (by simpa using eq)
    have plan : r.program.plans[bs.size]? = some q := by simp [eq,built_size before]
    exact ⟨_,.step prior plan rfl run⟩

theorem fixture_history (p env inputs needed remaining bags l)
    (prior : ∃ h, Traced p inputs env (some needed) bags h) (suffix : p.plans.drop bags.size = remaining) :
    ∃ h, Traced p inputs env (some needed) (testPrefix p env inputs needed remaining bags l).bags h := by
  induction remaining generalizing bags l with
  | nil => exact prior
  | cons q qs ih =>
    obtain ⟨_,prior⟩ := prior
    have plan : p.plans[bags.size]? = some q := by simpa using congrArg List.head? suffix
    have tail : p.plans.drop (bags.size + 1) = qs := by rw [← List.drop_drop,suffix]; rfl
    rw [testPrefix]
    split
    · rename_i skip
      exact ih _ _ ⟨_,.skip prior plan skip⟩ (by simpa using tail)
    rename_i active
    simp at active
    simp only
    split
    · exact ⟨_,prior⟩
    rename_i rows run
    exact ih _ _ ⟨_,.step prior plan (by simp [active]) (test_execution run)⟩ (by simpa using tail)

end DanaCore
