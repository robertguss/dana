import DanaCore.PlanSoundness

namespace DanaCore

theorem mapped_ok {α β : Type} {xs : List α} {ys : List β} {f : α → Except Code β}
    (ok : xs.mapM f = .ok ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,h,ok⟩ := ok_bind ok
    obtain ⟨vs,tail,ok⟩ := ok_bind ok
    cases ok
    intro y mem
    rcases List.mem_cons.mp mem with rfl|hm
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨z,hz,hv⟩ := ih tail y hm
    exact ⟨z,List.mem_cons_of_mem _ hz,hv⟩

def updateValue (row : List (String × Value)) (x : NamedExpr) : Except Code (String × Value) := do
  return (x.1,← evalExpr row x.2)

theorem assignment_lookup (fs row) (xs : List NamedExpr) (updates : List (String × Value)) (bound : bindings fs row)
    (valid : ∀ x ∈ xs, validExpr fs x.2 = true)
    (run : xs.mapM (updateValue row) = .ok updates) (n) :
    match xs.lookup n with
    | none => (updates ++ row).lookup n = row.lookup n
    | some e => ∃ v, (updates ++ row).lookup n = some v ∧ valueAt e.ty v := by
  induction xs generalizing updates with
  | nil => cases run; rfl
  | cons x xs ih =>
    obtain ⟨k,e⟩ := x
    rw [List.mapM_cons] at run
    obtain ⟨v,h,run⟩ := ok_bind run
    obtain ⟨vs,tail,run⟩ := ok_bind run
    cases run
    unfold updateValue at h
    obtain ⟨value,eval,h⟩ := ok_bind h
    cases h
    simp only [List.cons_append,List.lookup]
    cases eq : n == k
    · exact ih _ (fun x hx => valid x (List.mem_cons_of_mem _ hx)) tail
    · have typed := expression_sound _ _ bound e (valid _ List.mem_cons_self)
      rw [eval] at typed
      exact ⟨value,rfl,typed⟩

theorem lookup_name {t : TableTy} {n f} (h : t.lookup n = .ok f) : f.name = n := by
  unfold TableTy.lookup at h
  split at h <;> try contradiction
  rename_i eq
  cases h
  simpa using List.find?_some eq

theorem assigned_value (t reads i xs n f row updates)
    (typed : rowConforms t row)
    (valid : ∀ x ∈ xs, validExpr t.fields x.2 = true)
    (run : xs.mapM (updateValue (t.names.zip row)) = .ok updates)
    (field : assignedField t reads i xs n = .ok f) :
    ∃ v, (updates ++ t.names.zip row).lookup f.name = some v ∧ valueAt f.ty v := by
  have value := assignment_lookup _ _ _ _ (aligned_bindings typed) valid run n
  unfold assignedField at field
  cases eq : xs.lookup n <;> rw [eq] at field value
  · rw [lookup_name field,TableTy.names,value]
    exact lookup_value typed field
  · rename_i e
    dsimp only at field value
    split at field
    · obtain ⟨_,_,field⟩ := ok_bind field
      cases field
      exact value
    · cases e
      cases field
      exact value

theorem named_values (fs : List Field) (values : List (String × Value))
    (each : ∀ f ∈ fs, ∃ v, values.lookup f.name = some v ∧ valueAt f.ty v) :
    aligned fs ((fs.map Field.name).filterMap fun n => values.lookup n) := by
  induction fs with
  | nil => simp [aligned]
  | cons f fs ih =>
    obtain ⟨v,h,typed⟩ := each f List.mem_cons_self
    simp only [List.map_cons,List.filterMap_cons,h]
    exact aligned_cons.mpr ⟨typed,ih fun g mem => each g (List.mem_cons_of_mem _ mem)⟩

theorem derive_preserves (j assignments) : preservesSchema (.derive j assignments) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  obtain ⟨q,xs,hq,rfl,hx,_,typed⟩ := prior j a h
  unfold deriveType at check
  obtain ⟨_,valid,check⟩ := ok_bind check
  obtain ⟨fs,fields,check⟩ := ok_bind check
  cases check
  simp [require] at valid
  simp only [evalPlan,hq,hx] at run
  intro y mem
  obtain ⟨x,hmem,eval⟩ := mapped_ok run y mem
  obtain ⟨updates,values,eval⟩ := ok_bind eval
  cases eval
  rw [retain_names]
  apply aligned_relabel _ (retain_types _ _)
  apply named_values fs
  intro f hf
  obtain ⟨n,_,field⟩ := mapped_ok fields f hf
  exact assigned_value _ _ _ _ _ _ _ _ (typed x hmem) (fun z hz => valid.2.2 z.1 z.2 hz) values field

end DanaCore
