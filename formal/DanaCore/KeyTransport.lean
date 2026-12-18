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
    (gx : grainHolds t.names t.grain rows)
    (lookup : ns.mapM t.lookup = .ok keys) (unique : (ns ++ more).Nodup)
    (run : summarize t ns aggs rows = .ok ys) :
    grainHolds (ns ++ more) ⟨(ns::t.grain.keys).filter (subsetNames · ns),ns.isEmpty || t.grain.singleton⟩ ys := by
  unfold summarize at run
  obtain ⟨args,_,run⟩ := ok_bind run
  have hproj : ys.map (project (ns ++ more) ns) = (partitions t.names ns rows).map Prod.fst := by
    apply mapped_projection run Prod.fst (project (ns ++ more) ns)
    rintro ⟨k,rs⟩ mem y h
    obtain ⟨_,hk,eq⟩ := List.mem_map.mp mem
    cases eq
    obtain ⟨values,_,h⟩ := ok_bind h
    cases h
    have size := (group_schema _ _ _ _ _ typed lookup hk).1
    have names := (lookup_all _ _ _ lookup).1
    exact project_prefix _ _ _ _ (by simpa [← names] using size) (List.nodup_append.mp unique).1
  have hns : keyUnique (project (ns ++ more) ns) ys := by
    unfold keyUnique
    rw [hproj]
    simpa [List.Nodup,partitions,Function.comp_def] using group_keys_unique t.names ns rows
  have hsingle : ns.isEmpty = true → ys.length ≤ 1 := by
    intro h
    simp at h
    subst ns
    exact empty_key hns
  have hlen : ys.length = (groupKeys t.names ns rows).length := by
    have h1 := congrArg List.length hproj
    simpa [partitions] using h1
  have hsingle_in : t.grain.singleton = true → ys.length ≤ 1 := by
    intro hs
    have hrows := gx.1 hs
    rw [hlen]
    unfold groupKeys
    split
    · simp
    · cases rows with
      | nil => simp [firstPer]
      | cons r rs =>
        cases rs with
        | nil => simp [firstPer]
        | cons _ _ => simp at hrows
  refine ⟨fun h => ?_,fun k hk => ?_⟩
  · simp at h
    rcases h with h|h
    · exact hsingle (by simp [h])
    · exact hsingle_in h
  · obtain ⟨hmem,hsub⟩ := List.mem_filter.mp hk
    rcases List.mem_cons.mp hmem with rfl|hk_in
    · exact hns
    · cases ns with
      | nil => exact singleton_key (hsingle rfl) _
      | cons n₀ ns' =>
        have hsub' : k ⊆ n₀ :: ns' := fun m hm =>
          List.contains_iff_mem.mp (List.all_eq_true.mp hsub m hm)
        have hns_sub : n₀ :: ns' ⊆ t.names := by
          intro m hm
          have hnames := (lookup_all _ _ _ lookup).1
          rw [← hnames] at hm
          obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hm
          have hlk := (lookup_all _ _ _ lookup).2 f hf
          unfold TableTy.lookup at hlk
          cases hfd : t.fields.find? (·.name == f.name) with
          | none => simp [hfd] at hlk
          | some g =>
            simp [hfd] at hlk; subst hlk
            exact List.mem_map.mpr ⟨g,List.mem_of_find?_eq_some hfd,rfl⟩
        have hpart : ∀ g ∈ groupKeys t.names (n₀ :: ns') rows, ∃ r ∈ rows, project t.names (n₀ :: ns') r = g := by
          intro g hg
          simp only [groupKeys,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte] at hg
          obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (firstPer_subset id _ g hg)
          exact ⟨r,hr,rfl⟩
        have hnodup_ns : (n₀ :: ns').Nodup := (List.nodup_append.mp unique).1
        have hsub_proj : ∀ y ∈ ys, ∃ r ∈ rows, project (n₀ :: ns' ++ more) (n₀ :: ns') y = project t.names (n₀ :: ns') r ∧
            project (n₀ :: ns' ++ more) k y = project t.names k r := by
          have hmem_mapM : ∀ {α β : Type} (f : α → Except Code β) (xs : List α) (out : List β),
              xs.mapM f = .ok out → ∀ y ∈ out, ∃ x ∈ xs, f x = .ok y := by
            intro α β f xs
            induction xs with
            | nil => intro out h y hy; cases h; cases hy
            | cons x xs ih =>
              intro out h y hy
              rw [List.mapM_cons] at h
              obtain ⟨z,hz,h⟩ := ok_bind h
              obtain ⟨zs,hzs,h⟩ := ok_bind h
              cases h
              rcases List.mem_cons.mp hy with rfl|ht
              · exact ⟨x,List.mem_cons_self,hz⟩
              · obtain ⟨x',hx',hf⟩ := ih zs hzs y ht
                exact ⟨x',List.mem_cons_of_mem _ hx',hf⟩
          intro y hy
          obtain ⟨⟨gk,rs⟩,hgk_mem,hy_eq⟩ := hmem_mapM _ _ _ run y hy
          obtain ⟨_,hgk,hp_eq⟩ := List.mem_map.mp hgk_mem
          cases hp_eq
          obtain ⟨vals,_,hy_eq⟩ := ok_bind hy_eq
          cases hy_eq
          obtain ⟨r,hr,hreq⟩ := hpart gk hgk
          have hkl : gk.length = (n₀ :: ns').length := by
            have size := (group_schema _ _ _ _ _ typed lookup hgk).1
            simpa [← (lookup_all _ _ _ lookup).1] using size
          refine ⟨r,hr,?_,?_⟩
          · rw [project_prefix _ _ _ _ hkl hnodup_ns,hreq]
          · apply project_congr
            intro m hm
            have hmn : m ∈ n₀ :: ns' := hsub' hm
            have hlk1 := lookup_project (by simpa [TableTy.names] using (typed.2 r hr).1) hns_sub hmn
            have hlk2 : ((n₀ :: ns' ++ more).zip (gk ++ vals)).lookup m = ((n₀ :: ns').zip gk).lookup m := by
              rw [List.zip_append hkl.symm,List.lookup_append]
              have hfound : ∀ (as : List String) (xs : List Value),
                  as.length = xs.length → m ∈ as → ((as.zip xs).lookup m).isSome := by
                intro as
                induction as with
                | nil => intro _ _ hm; cases hm
                | cons a as ih =>
                  intro xs hlen hm
                  cases xs with
                  | nil => simp at hlen
                  | cons v vs =>
                    simp only [List.zip_cons_cons,List.lookup]
                    cases hma : (m == a) with
                    | true => rfl
                    | false =>
                      rcases List.mem_cons.mp hm with rfl|ht
                      · simp at hma
                      · exact ih vs (by simpa using hlen) ht
              cases h : ((n₀ :: ns').zip gk).lookup m with
              | some v => rfl
              | none =>
                have hs := hfound (n₀ :: ns') gk hkl.symm hmn
                rw [h] at hs; cases hs
            rw [hlk2,← hreq,hlk1]
        rw [keyUnique,List.pairwise_map]
        have hns' := List.pairwise_map.mp hns
        apply hns'.imp_of_mem
        intro y₁ y₂ hy₁ hy₂ hne heq
        obtain ⟨r₁,hr₁,hns₁,hk₁⟩ := hsub_proj y₁ hy₁
        obtain ⟨r₂,hr₂,hns₂,hk₂⟩ := hsub_proj y₂ hy₂
        rw [hk₁,hk₂] at heq
        have hr_eq : r₁ = r₂ := by
          obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr₁
          obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hr₂
          have hidx := congrArg Fin.val (indexed_unique (gx.2 k hk_in) ⟨i,hi⟩ ⟨j,hj⟩ heq)
          change i = j at hidx
          subst j
          rfl
        subst hr_eq
        exact hne (hns₁.trans hns₂.symm)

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
