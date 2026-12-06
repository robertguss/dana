import DanaCore.Admission
import DanaCore.SinkSafety

namespace DanaCore

theorem graph_checked {p ctx} (ok : check p ctx = .ok ()) :
    (∀ pair ∈ p.sources.zipIdx, checkSource p pair.2 pair.1 ctx = .ok ()) ∧
    (∀ pair ∈ p.plans.zipIdx, inferPlan p pair.2 pair.1.op ctx = .ok pair.1.ty) := by
  unfold check at ok
  split at ok
  · cases ok
  rename_i graph
  unfold checkGraph at graph
  split at graph
  · cases graph
  split at graph
  · cases graph
  rename_i sources
  refine ⟨checked_each sources,?_⟩
  intro pair mem
  have h := checked_each graph pair mem
  unfold checkPlan at h
  split at h
  · cases h
  rename_i ty eq
  simp [require] at h
  rw [eq,h]

theorem source_schema {p i s ctx} (ok : checkSource p i s ctx = .ok ()) :
    s.ty.accepted.fields = declaredFields p i s ∧ s.ty.quarantine = declaredQuarantine p i s ∧
    s.ty.accepted.grain = normalize ⟨s.keys,false⟩ := by
  unfold checkSource at ok
  split at ok
  · cases ok
  rename_i eq
  simpa [and_assoc] using eq

theorem column_fields (cs : List Column) (origins : List Origin) (vs : List Value)
    (valid : columnRow cs vs) :
    let fs := cs.map fun c => Field.mk c.name c.ty c.label ⟨c.risk,origins⟩ .raw
    vs.length = fs.length ∧ ∀ pair ∈ fs.zip vs, valueAt pair.1.ty pair.2 := by
  induction cs generalizing vs with
  | nil => simpa [columnRow] using valid
  | cons c cs ih =>
    cases vs with
    | nil => simp [columnRow] at valid
    | cons v vs =>
      simp [columnRow] at valid
      have tail := ih vs (by simpa [columnRow] using And.intro valid.1 valid.2.2)
      simp at tail ⊢
      exact ⟨tail.1,valid.2.1,tail.2⟩

theorem checked_admission {p i s ctx records result}
    (checked : check p ctx = .ok ()) (member : (s,i) ∈ p.sources.zipIdx)
    (ok : admitRows s records = .ok result) :
    (∀ x ∈ result.1, rowConforms s.ty.accepted x) ∧
    (∀ t, s.ty.quarantine = some t → ∀ x ∈ result.2, rowConforms t x) := by
  obtain ⟨fields,bad,_⟩ := source_schema ((graph_checked checked).1 _ member)
  constructor
  · intro x hx
    unfold rowConforms
    rw [fields]
    exact column_fields _ _ _ (admission_rows _ _ _ ok x hx)
  · intro t ht x hx
    rw [bad] at ht
    obtain ⟨n,_,_,bound,col,kind,rfl⟩ := (quarantine_sound _ _ _ ok).2 x hx
    unfold declaredQuarantine at ht
    split at ht
    · cases ht
    · cases ht
      simp [rowConforms,textValue,conforms]
      omega

end DanaCore

namespace DanaCore

def aligned (fs : List Field) (vs : List Value) :=
  vs.length = fs.length ∧ ∀ pair ∈ fs.zip vs, valueAt pair.1.ty pair.2

theorem aligned_bindings {fs vs} (h : aligned fs vs) :
    bindings fs ((fs.map Field.name).zip vs) := by
  induction fs generalizing vs with
  | nil => simp [bindings]
  | cons f fs ih =>
    cases vs with
    | nil => simp [aligned] at h
    | cons v vs =>
      simp [aligned] at h
      have tail := ih (by simpa [aligned] using And.intro h.1 h.2.2 : aligned fs vs)
      intro n g found
      by_cases eq : f.name = n
      · simp [eq] at found
        subst g
        exact ⟨v,by simp [eq],h.2.1⟩
      · simp [eq] at found
        simpa [List.lookup,show (n == f.name) = false by simp [Ne.symm eq]] using tail n g found

theorem row_expression {t row e} (h : rowConforms t row) (valid : validExpr t.fields e = true) :
    safeResult (valueAt e.ty) (evalExpr (t.names.zip row) e) :=
  expression_sound _ _ (aligned_bindings h) _ valid

theorem serialized_type (f v) (h : valueAt f.ty v) : valueAt f.ty (serializeCell (f,v)) := by
  unfold serializeCell
  dsimp only
  split
  · rename_i x eq
    exact ⟨h.1,by have ok := h.2; rw [eq] at ok; exact ok⟩
  · exact h

theorem serialized_row {fs vs} (h : aligned fs vs) :
    aligned fs ((fs.zip vs).map serializeCell) := by
  induction fs generalizing vs with
  | nil => simp [aligned]
  | cons f fs ih =>
    cases vs with
    | nil => simp [aligned] at h
    | cons v vs =>
      simp [aligned] at h
      have tail := ih (by simpa [aligned] using And.intro h.1 h.2.2 : aligned fs vs)
      simp [aligned] at tail ⊢
      exact ⟨tail.1,serialized_type f v h.2.1,tail.2⟩

theorem intent_sound (i s rows x) (typed : ∀ r ∈ rows, rowConforms s.ty.input r)
    (ok : makeIntent i s rows = .ok x) :
    (∀ r ∈ x.rows, rowConforms s.ty.input r) ∧
    (∀ db table keys, s.ty.destination = .dbUpsert db table keys →
      (x.rows.map (project s.ty.input.names keys)).Nodup) := by
  unfold makeIntent at ok
  cases d : s.ty.destination with
  | stdout => simp [d] at ok; cases ok; exact ⟨typed,by simp⟩
  | file path priv sanitize =>
    cases sanitize <;> simp [d] at ok <;> cases ok
    · exact ⟨typed,by simp⟩
    · refine ⟨?_,by simp⟩
      intro r member
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
      exact serialized_row (typed v hv)
  | dbUpsert db table keys =>
    by_cases unique : (rows.map (project s.ty.input.names keys)).Nodup <;>
      simp [d,unique] at ok <;> cases ok
    exact ⟨typed,by simpa using unique⟩

end DanaCore
