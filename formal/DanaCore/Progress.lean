import DanaCore.FixtureSoundness

namespace DanaCore

def scalarErrors (x : Except Code α) := safeResult (fun _ => True) x

theorem scalarOnly {P : α → Prop} {x} (h : safeResult P x) : scalarErrors x := by
  cases x with
  | ok => exact True.intro
  | error => exact h

theorem thenSafe {x : Except Code α} {f : α → Except Code β}
    (first : scalarErrors x) (next : ∀ a, x = .ok a → scalarErrors (f a)) : scalarErrors (x >>= f) := by
  cases x with
  | error => exact first
  | ok a => exact next a rfl

theorem arguments_safe (t rows arg) (ops : List α)
    (typed : typedBag t rows) (valid : ∀ x ∈ ops, (arg x).all (validExpr t.fields)) :
    scalarErrors (rows.mapM (arguments t.names arg ops)) := by
  apply safeMap
  intro r hr
  apply safeMap
  intro x hx
  have h := valid x hx
  cases eq : arg x with
  | none => exact True.intro
  | some e =>
    rw [eq] at h
    exact safeBind (row_expression (typed.2 _ hr) h) (fun _ _ => True.intro)

theorem summary_progress (t ns aggs rows) (typed : typedBag t rows)
    (valid : ∀ x ∈ aggs, (Agg.checkedType x.2 t).isOk) :
    scalarErrors (summarize t ns aggs rows) := by
  have allowed : ∀ x ∈ aggs, x.2.allowed && x.2.arg.all (validExpr t.fields) := by
    intro x hx
    have ok := valid x hx
    unfold Agg.checkedType at ok
    split at ok <;> first | assumption | contradiction
  unfold summarize
  apply thenSafe (arguments_safe _ _ _ _ typed (fun x h => (Bool.and_eq_true_iff.mp (allowed x h)).2))
  intro args run
  apply safeMap
  intro pair _
  refine safeBind (safeMap ?_) (fun _ _ => True.intro)
  intro entry mem
  obtain ⟨⟨name,a⟩,idx⟩ := entry
  have ha := allowed _ (List.mem_of_getElem? (List.mem_zipIdx_iff_le_and_getElem?_sub.mp mem).2)
  have check : a.checkedType t = .ok a.output := by
    unfold Agg.checkedType
    exact ite_eq_left ha
  refine safeBind (reduction_sound _ _ _ _ check ?_) (fun _ _ => True.intro)
  intro e he
  apply column_typed _ _ _ _ _ _ _ _ _ typed run _ mem he
  · have h := (Bool.and_eq_true_iff.mp ha).2
    simpa [he] using h
  · intro vs hv
    obtain ⟨⟨r,vs⟩,hm,rfl⟩ := List.mem_map.mp hv
    exact (List.of_mem_zip (List.mem_filter.mp hm).1).2

theorem window_progress (t ns orders wins rows) (typed : typedBag t rows)
    (valid : ∀ x ∈ wins, Win.allowed t x.2) :
    scalarErrors (windowRows t ns orders wins rows) := by
  unfold windowRows
  apply thenSafe (arguments_safe _ _ _ _ typed (fun x h => (Bool.and_eq_true_iff.mp (valid x h)).1))
  intro args run
  apply safeMap
  intro pair _
  refine safeBind (safeMap ?_) (fun _ _ => True.intro)
  intro entry mem
  obtain ⟨⟨name,w⟩,idx⟩ := entry
  have hw := valid _ (List.mem_of_getElem? (List.mem_zipIdx_iff_le_and_getElem?_sub.mp mem).2)
  refine safeBind (window_payload _ _ _ _ _ hw ?_) (fun _ _ => True.intro)
  intro e he
  apply column_typed _ _ _ _ _ _ _ _ _ typed run _ mem he
  · simpa [he] using (Bool.and_eq_true_iff.mp hw).1
  · intro vs hv
    obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp hv
    exact List.mem_of_getElem? eq

theorem filter_progress (t rows e) (typed : typedBag t rows) (valid : validExpr t.fields e) :
    scalarErrors (whereRows t.names e rows) := by
  induction rows with
  | nil => exact True.intro
  | cons r rs ih =>
    have head := row_expression (typed.2 r List.mem_cons_self) valid
    have tail := ih ⟨typed.1,fun x h => typed.2 x (List.mem_cons_of_mem _ h)⟩
    rw [whereRows]
    split
    · rename_i h
      rw [h] at head
      exact head
    split
    · rename_i h
      rw [h] at tail
      exact tail
    exact True.intro

end DanaCore

namespace DanaCore

theorem filter_safe {xs : List α} {f : α → Except Code Bool}
    (safe : ∀ x ∈ xs, scalarErrors (f x)) : scalarErrors (xs.filterM f) := by
  unfold List.filterM
  refine thenSafe ?_ (fun _ _ => True.intro)
  generalize ([] : List α) = acc
  induction xs generalizing acc with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [List.filterAuxM]
    refine thenSafe (safe x List.mem_cons_self) ?_
    intro b _
    cases b <;> exact ih (fun y h => safe y (List.mem_cons_of_mem _ h)) _

theorem flag_progress (t ns aggs rows summary k person) (typed : typedBag t rows)
    (valid : ∀ x ∈ aggs, (Agg.checkedType x.2 t).isOk) :
    scalarErrors (suppressionFlags t ns aggs rows summary k person) := by
  apply safeMap
  intro measure hm
  refine safeBind (safeMap ?_) (fun _ _ => True.intro)
  intro row _
  refine thenSafe (filter_safe ?_) (fun _ _ => True.intro)
  intro x hx
  rcases List.mem_cons.mp hm with rfl|mem
  · exact True.intro
  obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp mem
  have ok := valid pair hp
  unfold Agg.checkedType at ok
  split at ok <;> try contradiction
  rename_i allowed
  have h := (Bool.and_eq_true_iff.mp allowed).2
  dsimp only
  cases eq : pair.2.arg with
  | none => exact True.intro
  | some e =>
    rw [eq] at h
    exact safeBind (row_expression (typed.2 x (List.mem_filter.mp hx).1) h) (fun _ _ => True.intro)

theorem pivot_error (t n keep cols rows seen e)
    (failed : validatePivot t n keep cols rows seen = .error e) : e = .pivot := by
  induction rows generalizing seen with
  | nil => cases failed
  | cons r rs ih =>
    rw [validatePivot] at failed
    split at failed
    · dsimp only at failed
      split at failed
      · cases failed; rfl
      exact ih _ failed
    cases failed
    rfl

theorem map_error {α β : Type} {xs : List α} {f : α → Except Code β} {e}
    (failed : xs.mapM f = .error e) : ∃ x ∈ xs, f x = .error e := by
  induction xs with
  | nil => cases failed
  | cons x xs ih =>
    rw [List.mapM_cons] at failed
    cases h : f x <;> rw [h] at failed
    · cases failed
      exact ⟨x,List.mem_cons_self,h⟩
    cases tail : xs.mapM f <;> rw [tail] at failed <;> cases failed
    obtain ⟨y,hy,eq⟩ := ih tail
    exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩

theorem prior_earlier {p i j t} (h : priorTy p i j = .ok t) : j < i := by
  unfold priorTy at h
  rw [List.getElem?_take] at h
  by_cases lt : j < i
  · exact lt
  simp [lt] at h

theorem prior_extend {p i j t k} (h : priorTy p i j = .ok t) (le : i ≤ k) :
    priorTy p k j = .ok t := by
  have lt := prior_earlier h
  simpa [priorTy,List.getElem?_take,lt,Nat.lt_of_lt_of_le lt le] using h

theorem suppression_progress (p ctx i bags j q c tags coarser k person drop cols out)
    (checked : check p ctx = .ok ()) (prior : typedParents p i bags)
    (h : (p.plans.take i)[j]? = some q)
    (checkType : suppressionType p q c tags coarser k person drop cols = .ok out) :
    scalarErrors (suppress p bags j k person drop cols) := by
  obtain ⟨ty,found⟩ := prior_found h
  obtain ⟨_,summary,_,_,hs,_⟩ := prior j _ ty
  have member : (q,j) ∈ p.plans.zipIdx := by simp [List.mem_zipIdx_iff_le_and_getElem?_sub,found]
  obtain ⟨_,_,raw,_⟩ := inferred_raw ((graph_checked checked).2 _ member)
  unfold suppressionType at checkType
  split at checkType <;> try contradiction
  rename_i base ns aggs op
  simp only [op,inferRaw] at raw
  obtain ⟨t,ht,raw⟩ := ok_bind raw
  obtain ⟨b,rows,hb,rfl,hr,typed⟩ := prior base _ (prior_extend ht (Nat.le_of_lt (prior_earlier ty)))
  unfold summaryType at raw
  obtain ⟨_,_,raw⟩ := ok_bind raw
  obtain ⟨_,_,raw⟩ := ok_bind raw
  obtain ⟨_,_,raw⟩ := ok_bind raw
  obtain ⟨_,valid,_⟩ := ok_bind raw
  simp [require] at valid
  simp only [suppress,found,op,hb,Option.map_some,hr,hs]
  exact thenSafe (flag_progress _ _ _ _ _ _ _ typed (fun x hx => valid _ _ hx)) (fun _ _ => True.intro)

end DanaCore
