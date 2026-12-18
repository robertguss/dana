import DanaCore.CellKeys

namespace DanaCore

theorem filtered_projection_sublist {xs : List α} (f : α → Option β) (before : α → γ) (after : β → γ)
    (same : ∀ x ∈ xs, ∀ y, f x = some y → after y = before x) :
    ((xs.filterMap f).map after).Sublist (xs.map before) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have sub := ih (fun a h => same a (List.mem_cons_of_mem _ h))
    rw [List.filterMap_cons,List.map_cons]
    cases h : f x with
    | none => exact sub.cons _
    | some y =>
      simp only [List.map_cons,same x List.mem_cons_self y h]
      exact sub.cons_cons _

theorem mask_lookup (fs r drop cols aggs hide n) (typed : aligned fs r)
    (safe : maskable drop cols aggs n = false) :
    ((fs.map Field.name).zip ((fs.zip r).map (maskedValue drop cols aggs hide))).lookup n =
      ((fs.map Field.name).zip r).lookup n := by
  induction fs generalizing r with
  | nil => simp
  | cons f fs ih =>
    cases r with
    | nil => simp
    | cons v vs =>
      by_cases eq : n = f.name
      · subst n; simp [maskedValue,safe]
      · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using ih vs (aligned_cons.mp typed).2

theorem mask_grain (t drop cols aggs flags rows) (valid : keyBag t rows)
    (safe : ∀ k ∈ t.grain.keys, ∀ n ∈ k, maskable drop cols aggs n = false) :
    grainHolds t.names t.grain (maskRows t drop cols aggs flags rows) := by
  unfold maskRows
  constructor
  · intro single
    apply Nat.le_trans (List.length_filterMap_le _ _)
    simpa using valid.2.1 single
  intro k hk
  unfold keyUnique
  apply List.Pairwise.sublist _ (valid.2.2 k hk)
  have eq : rows.map (project t.names k) = rows.zipIdx.map (fun x => project t.names k x.1) := by
    change _ = rows.zipIdx.map (project t.names k ∘ Prod.fst)
    rw [← List.map_map]
    simp
  rw [eq]
  apply filtered_projection_sublist
  rintro ⟨x,i⟩ hx y h
  have mem : x ∈ rows := by simpa using List.mem_map_of_mem (f := Prod.fst) hx
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact project_congr k (fun n hn => mask_lookup _ _ _ _ _ _ _ (valid.1.2 x mem) (safe k hk n hn))

theorem normalized_subset {g : Grain} {ns : List String} (sub : ∀ k ∈ g.keys, k ⊆ ns) :
    ∀ k ∈ (normalize g).keys, k ⊆ ns := by
  unfold normalize
  split
  · simp
  intro k hk
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp
    (List.mem_filter.mp (List.mem_mergeSort.mp hk)).1)
  exact fun _ h => sub l hl (by simpa using h)

theorem summary_key_names {p j base ns aggs ctx t}
    (checked : inferPlan p j (.summarize base ns aggs) ctx = .ok t) :
    (∀ k ∈ t.grain.keys, k ⊆ ns) ∧ ∀ n ∈ ns, n ∉ aggs.map Prod.fst := by
  have unique := (inferred_raw checked).1
  unfold inferPlan at checked
  obtain ⟨_,raw,checked⟩ := ok_bind checked
  obtain ⟨_,_,checked⟩ := ok_bind checked
  cases checked
  simp only [inferRaw] at raw
  obtain ⟨_,_,raw⟩ := ok_bind raw
  unfold summaryType at raw
  obtain ⟨_,_,raw⟩ := ok_bind raw
  obtain ⟨_,_,raw⟩ := ok_bind raw
  obtain ⟨keys,lookup,raw⟩ := ok_bind raw
  obtain ⟨_,_,raw⟩ := ok_bind raw
  cases raw
  constructor
  · apply normalized_subset
    intro k hk
    have sub := (List.mem_filter.mp hk).2
    exact fun m hm => List.contains_iff_mem.mp (List.all_eq_true.mp sub m hm)
  · simp only [retain,TableTy.names,List.map_append,List.map_map,Function.comp_def] at unique
    change (keys.map Field.name ++ aggs.map Prod.fst).Nodup at unique
    rw [(lookup_all _ _ _ lookup).1] at unique
    exact fun n hn h => (List.nodup_append.mp unique).2.2 n hn n h rfl

theorem suppression_shape {p q c tags coarser k person drop cols out base ns aggs}
    (summary : q.op = .summarize base ns aggs)
    (check : suppressionType p q c tags coarser k person drop cols = .ok out) :
    out.names = q.ty.names ∧ out.grain = q.ty.grain ∧
      ∀ n ∈ ns, n ∉ aggs.map Prod.fst → maskable drop cols aggs n = false := by
  obtain ⟨_,fields⟩ := suppression_fields _ _ _ _ _ _ _ _ _ _ _ _ _ summary check
  have names : out.names = q.ty.names := by simp [TableTy.names,fields,Function.comp_def,suppressedField]
  refine ⟨names,?_⟩
  unfold suppressionType at check
  rw [summary] at check
  dsimp only at check
  have safe : ∀ n ∈ ns, n ∉ aggs.map Prod.fst → maskable drop cols aggs n = false := by
    intro n _ absent
    cases cols with
    | none => simp [maskable,absent]
    | some names =>
      have sub : subsetNames names (aggs.map Prod.fst) := by
        split at check <;> try contradiction
        repeat obtain ⟨_,_,check⟩ := ok_bind check
        grind [require]
      have outside : n ∉ names := fun h => absent (intact_key sub h)
      simp [maskable,outside]
  refine ⟨?_,safe⟩
  repeat first
    | obtain ⟨_,_,check⟩ := ok_bind check
    | split at check
    | contradiction
    | have eq := authorized_type check; subst out; rfl

end DanaCore

namespace DanaCore

theorem suppression_keys (p i ctx bags j q c tags coarser k person drop cols out ys)
    (checked : check p ctx = .ok ()) (prior : keyParents p i bags) (h : (p.plans.take i)[j]? = some q)
    (check : suppressionType p q c tags coarser k person drop cols = .ok out)
    (run : suppress p bags j k person drop cols = .ok ys) : grainHolds out.names out.grain ys := by
  obtain ⟨ty,found⟩ := prior_found h
  obtain ⟨_,rows,_,_,hx,valid⟩ := prior j _ ty
  have member : (q,j) ∈ p.plans.zipIdx := by simp [List.mem_zipIdx_iff_le_and_getElem?_sub,found]
  have inferred : inferPlan p j q.op ctx = .ok q.ty := (graph_checked checked).2 _ member
  unfold suppress at run
  rw [found] at run
  dsimp only at run
  split at run <;> try contradiction
  rename_i base ns aggs summary
  obtain ⟨names,grain,safe⟩ := suppression_shape summary check
  rw [summary] at inferred
  obtain ⟨sub,disjoint⟩ := summary_key_names inferred
  simp only [hx] at run
  repeat split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  rw [names,grain]
  apply mask_grain _ _ _ _ _ _ valid
  intro key hk n hn
  have mem := sub key hk hn
  exact safe n mem (disjoint n mem)

theorem groups_keys (j k person mode) : preservesKeys (.groups j k person mode) := by
  intro p i ctx t inputs bags perms macs ys checked prior _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  exact suppression_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked prior h check run

theorem cells_keys (j k person cols) : preservesKeys (.cells j k person cols) := by
  intro p i ctx t inputs bags perms macs ys checked prior _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  exact suppression_keys _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked prior h check run

theorem shuffle_keys (j) : preservesKeys (.shuffle j) := by
  apply selection_keys _ j rfl
  intro p i ctx t check
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  exact ⟨_,(prior_found h).1,rfl,rfl⟩

theorem declassify_keys (j n reason) : preservesKeys (.declassify j n reason) := by
  apply selection_keys _ j rfl
  intro p i ctx t check
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  refine ⟨_,(prior_found h).1,?_,rfl⟩
  rw [TableTy.names,List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

end DanaCore
