import DanaCore.Keys
import DanaCore.Selection
import DanaCore.ColumnSoundness

namespace DanaCore

theorem selected_grain {ns g xs ys} (sub : selected xs ys) (valid : grainHolds ns g xs) :
    grainHolds ns g ys :=
  ⟨fun h => Nat.le_trans (selection_size sub) (valid.1 h),fun k h => selection_key sub _ (valid.2 k h)⟩

theorem lookup_present {ns : List String} {row : List Value} (size : row.length = ns.length)
    {n} (mem : n ∈ ns) : ∃ v, (ns.zip row).lookup n = some v := by
  induction ns generalizing row with
  | nil => contradiction
  | cons a ns ih =>
    cases row with
    | nil => simp at size
    | cons v vs =>
      by_cases h : n = a
      · simp [h]
      · simpa [List.lookup,beq_eq_false_iff_ne.mpr h] using ih (by simpa using size : vs.length = ns.length)
          (by simpa [h] using mem)

theorem project_congr {a b : List String} {x y : List Value} (k : List String)
    (eq : ∀ n ∈ k, (a.zip x).lookup n = (b.zip y).lookup n) :
    project a k x = project b k y := by
  induction k with
  | nil => rfl
  | cons n ns ih =>
    have tail := ih (fun m h => eq m (List.mem_cons_of_mem _ h))
    unfold project at *
    simp only [List.filterMap_cons,eq n List.mem_cons_self,tail]

theorem project_prefix (ns more : List String) (row extra : List Value)
    (size : row.length = ns.length) (unique : ns.Nodup) :
    project (ns ++ more) ns (row ++ extra) = row := by
  induction ns generalizing row with
  | nil => simp at size; simp [size,project]
  | cons n ns ih =>
    cases row with
    | nil => simp at size
    | cons v vs =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      have rest := ih vs (by simpa using size) tail
      have eq : project ((n::ns) ++ more) ns ((v::vs) ++ extra) =
          project (ns ++ more) ns (vs ++ extra) := by
        apply project_congr
        intro m hm
        have ne : m ≠ n := by rintro rfl; contradiction
        simp [List.lookup,beq_eq_false_iff_ne.mpr ne]
      rw [rest] at eq
      unfold project at eq ⊢
      rw [List.filterMap_cons,eq]
      simp

theorem lookup_project {ns keep : List String} {row : List Value} (size : row.length = ns.length)
    (sub : keep ⊆ ns) {n} (mem : n ∈ keep) :
    (keep.zip (project ns keep row)).lookup n = (ns.zip row).lookup n := by
  induction keep with
  | nil => contradiction
  | cons a keep ih =>
    obtain ⟨v,h⟩ := lookup_present size (sub List.mem_cons_self)
    unfold project at *
    rw [List.filterMap_cons,h]
    by_cases eq : n = a
    · simp [eq,h]
    · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
        (by simpa [eq] using mem)

theorem intact_projection {ns keep : List String} {row : List Value} (size : row.length = ns.length)
    (sub : keep ⊆ ns) {k} (intact : k ⊆ keep) :
    project keep k (project ns keep row) = project ns k row :=
  project_congr k fun _ mem => lookup_project size sub (intact mem)

theorem mapped_key {xs : Rows} {old new : List Value → List Value}
    (valid : keyUnique old xs) (f : List Value → List Value)
    (same : ∀ x ∈ xs, new (f x) = old x) : keyUnique new (xs.map f) := by
  unfold keyUnique
  rw [List.map_map,List.map_congr_left (f := new ∘ f) (g := old) same]
  exact valid

theorem projected_grain {ns keep : List String} {g : Grain} {xs : Rows} (shape : ∀ r ∈ xs, r.length = ns.length)
    (sub : keep ⊆ ns) (valid : grainHolds ns g xs) :
    grainHolds keep {g with keys := g.keys.filter (subsetNames · keep)}
      (xs.map (project ns keep)) := by
  refine ⟨fun h => by simpa using valid.1 h,?_⟩
  intro k hk
  obtain ⟨mem,intact⟩ := List.mem_filter.mp hk
  simp [subsetNames] at intact
  exact mapped_key (valid.2 k mem) _ fun x hx => intact_projection (shape x hx) sub intact

theorem distinct_grain {ns : List String} {g : Grain} {xs : Rows} (shape : ∀ r ∈ xs, r.length = ns.length)
    (unique : ns.Nodup) (valid : grainHolds ns g xs) :
    grainHolds ns {g with keys := ns::g.keys} (firstPer id xs) := by
  have prior := selected_grain (selected_sublist (first_sublist id xs)) valid
  refine ⟨prior.1,?_⟩
  intro k hk
  rcases List.mem_cons.mp hk with rfl|h
  · have eq : ∀ x ∈ firstPer id xs, project k k x = id x := by
      intro x hx
      simpa using project_prefix k [] x [] (shape x (firstPer_subset _ _ _ hx)) unique
    unfold keyUnique
    rw [List.map_congr_left eq]
    exact dedupe_unique id xs
  · exact prior.2 k h

theorem deduped_grain {ns g xs} (k) (valid : grainHolds ns g xs) :
    grainHolds ns {g with keys := k::g.keys} (firstPer (project ns k) xs) := by
  have prior := selected_grain (selected_sublist (first_sublist (project ns k) xs)) valid
  refine ⟨prior.1,?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl|h
  · exact dedupe_unique _ _
  · exact prior.2 j h

end DanaCore

namespace DanaCore

theorem mapped_projection {α β γ : Type} {xs : List α} {ys : List β} {f : α → Except Code β}
    (run : xs.mapM f = .ok ys) (before : α → γ) (after : β → γ)
    (same : ∀ x ∈ xs, ∀ y, f x = .ok y → after y = before x) :
    ys.map after = xs.map before := by
  induction xs generalizing ys with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y,h,run⟩ := ok_bind run
    obtain ⟨zs,tail,run⟩ := ok_bind run
    cases run
    rw [List.map_cons,List.map_cons,same x List.mem_cons_self y h,
      ih tail (fun a ha => same a (List.mem_cons_of_mem _ ha))]

theorem grouping_grain {names ns rows} (unique : keyUnique (project names ns) rows) :
    grainHolds names ⟨[ns],ns.isEmpty⟩ rows := by
  refine ⟨?_,by simpa using unique⟩
  intro h
  simp at h
  subst ns
  exact empty_key unique

theorem summary_grain (t ns keys aggs rows ys more) (typed : typedBag t rows)
    (lookup : ns.mapM t.lookup = .ok keys) (unique : (ns ++ more).Nodup)
    (run : summarize t ns aggs rows = .ok ys) :
    grainHolds (ns ++ more) ⟨[ns],ns.isEmpty⟩ ys := by
  apply grouping_grain
  unfold summarize at run
  obtain ⟨args,_,run⟩ := ok_bind run
  unfold keyUnique
  rw [mapped_projection run Prod.fst (project (ns ++ more) ns) ?_]
  · simpa [List.Nodup,partitions,Function.comp_def] using group_keys_unique t.names ns rows
  rintro ⟨k,rs⟩ mem y h
  obtain ⟨_,hk,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨values,_,h⟩ := ok_bind h
  cases h
  have size := (group_schema _ _ _ _ _ typed lookup hk).1
  have names := (lookup_all _ _ _ lookup).1
  exact project_prefix _ _ _ _ (by simpa [← names] using size) (List.nodup_append.mp unique).1

theorem wider_grain (t n v cols rows ys) (typed : typedBag t rows)
    (unique : (t.names.filter (fun x => x != n && x != v) ++ cols).Nodup)
    (run : wider t n v cols rows = .ok ys) :
    let ns := t.names.filter (fun x => x != n && x != v)
    grainHolds (ns ++ cols) ⟨[ns],ns.isEmpty⟩ ys := by
  unfold wider at run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  apply grouping_grain
  apply mapped_key (dedupe_unique id _)
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (firstPer_subset _ _ _ hk)
  apply project_prefix _ _ _ _ _ (List.nodup_append.mp unique).1
  simpa [TableTy.names,List.filter_map,Function.comp_def] using
    (filtered_projection t r (fun x => x != n && x != v) typed.1 (typed.2 r hr)).1

end DanaCore
