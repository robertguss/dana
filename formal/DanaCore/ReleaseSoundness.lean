import DanaCore.PivotSoundness

namespace DanaCore

theorem authorized_type {tags eligible t out} (ok : authorize tags eligible t = .ok out) : out = t := by
  unfold authorize at ok
  split at ok <;> cases ok
  rfl

theorem prior_found {p i j q} (h : (p.plans.take i)[j]? = some q) :
    priorTy p i j = .ok q.ty ∧ p.plans[j]? = some q := by
  refine ⟨by simp [priorTy,h],?_⟩
  rw [List.getElem?_take] at h
  split at h <;> first | assumption | contradiction

theorem shuffle_fields (p i ctx t j) (check : inferRaw p i (.shuffle j) ctx = .ok t) :
    ∃ a, priorTy p i j = .ok a ∧ t.fields.map Field.ty = a.fields.map Field.ty := by
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  exact ⟨_,(prior_found h).1,rfl⟩

theorem shuffle_preserves (j) : preservesSchema (.shuffle j) :=
  selection_schema _ j rfl (fun p i ctx t => shuffle_fields p i ctx t j)

theorem declassify_preserves (j n reason) : preservesSchema (.declassify j n reason) := by
  apply selection_schema _ j rfl
  intro p i ctx t check
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  refine ⟨_,(prior_found h).1,?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

theorem mask_schema (drop cols aggs coarser tags d hide fs vs) (valid : aligned fs vs) :
    aligned ((fs.map (suppressedField drop cols aggs coarser tags d)).map Prod.fst)
      ((fs.zip vs).map (maskedValue drop cols aggs hide)) := by
  induction fs generalizing vs with
  | nil => simp [aligned]
  | cons f fs ih =>
    cases vs with
    | nil => simp [aligned] at valid
    | cons v vs =>
      obtain ⟨head,tail⟩ := aligned_cons.mp valid
      apply aligned_cons.mpr
      refine ⟨?_,ih _ tail⟩
      simp only [suppressedField,maskedValue]
      cases maskable drop cols aggs f.name
      · exact head
      · refine ⟨rfl,?_⟩
        cases hide f.name
        · exact optional_lift head.2 (fun _ => rfl)
        · rfl

theorem masked_rows (t drop cols aggs coarser tags d flags rows)
    (valid : typedBag t rows) :
    ∀ y ∈ maskRows t drop cols aggs flags rows,
      aligned ((t.fields.map (suppressedField drop cols aggs coarser tags d)).map Prod.fst) y := by
  intro y hy
  obtain ⟨⟨r,g⟩,mem,h⟩ := List.mem_filterMap.mp hy
  have hr : r ∈ rows := by
    have m := List.mem_map_of_mem (f := Prod.fst) mem
    simpa using m
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact mask_schema _ _ _ _ _ _ _ _ _ (valid.2 r hr)

end DanaCore

namespace DanaCore

theorem suppression_fields (p q c tags coarser k person drop cols out base ns aggs)
    (summary : q.op = .summarize base ns aggs)
    (check : suppressionType p q c tags coarser k person drop cols = .ok out) :
    ∃ d, out.fields = (q.ty.fields.map (suppressedField drop cols aggs coarser tags d)).map Prod.fst := by
  unfold suppressionType at check
  rw [summary] at check
  dsimp only at check
  repeat first
    | obtain ⟨_,_,check⟩ := ok_bind check
    | split at check
    | contradiction
    | have eq := authorized_type check; subst out; exact ⟨_,rfl⟩

theorem suppression_schema (p i bags j q c tags coarser k person drop cols out ys)
    (prior : typedParents p i bags) (h : (p.plans.take i)[j]? = some q)
    (check : suppressionType p q c tags coarser k person drop cols = .ok out)
    (run : suppress p bags j k person drop cols = .ok ys) :
    ∀ y ∈ ys, rowConforms out y := by
  obtain ⟨ty,found⟩ := prior_found h
  obtain ⟨_,rows,_,_,hx,typed⟩ := prior j _ ty
  unfold suppress at run
  rw [found] at run
  dsimp only at run
  split at run <;> try contradiction
  rename_i base ns aggs summary
  obtain ⟨d,fields⟩ := suppression_fields _ _ _ _ _ _ _ _ _ _ _ _ _ summary check
  simp only [hx] at run
  repeat split at run <;> try contradiction
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  unfold rowConforms
  rw [fields]
  exact masked_rows _ _ _ _ _ _ _ _ _ typed

theorem groups_preserve (j k person mode) : preservesSchema (.groups j k person mode) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  exact suppression_schema _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior h check run

theorem cells_preserve (j k person cols) : preservesSchema (.cells j k person cols) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  exact suppression_schema _ _ _ _ _ _ _ _ _ _ _ _ _ _ prior h check run

end DanaCore

namespace DanaCore

theorem pseudo_row (macs n key version tags fs vs out) (valid : aligned fs vs)
    (run : ((fs.map Field.name).zip vs).mapM (pseudonymCell macs n key version) = .ok out) :
    aligned (fs.map (pseudoField n tags)) out := by
  induction fs generalizing vs out with
  | nil => cases run; simp [aligned]
  | cons f fs ih =>
    cases vs with
    | nil => simp [aligned] at valid
    | cons v vs =>
      obtain ⟨head,tail⟩ := aligned_cons.mp valid
      simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons] at run
      obtain ⟨x,h,run⟩ := ok_bind run
      obtain ⟨xs,hxs,run⟩ := ok_bind run
      cases run
      apply aligned_cons.mpr
      refine ⟨?_,ih _ _ tail hxs⟩
      by_cases eq : f.name = n
      · simp [pseudonymCell,eq] at h
        split at h <;> try contradiction
        cases h
        simp [pseudoField,eq,valueAt,conforms]
      · simp [pseudonymCell,eq] at h
        cases h
        simpa [pseudoField,eq] using head

theorem pseudo_preserves (j n key version) : preservesSchema (.pseudonymize j n key version) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨ty,found⟩ := prior_found h
  obtain ⟨_,rows,_,_,hx,typed⟩ := prior j _ ty
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  simp only [evalPlan,found,hx] at run
  intro y mem
  obtain ⟨x,hm,eval⟩ := mapped_ok run y mem
  exact aligned_relabel (pseudo_row _ _ _ _ _ _ _ _ (typed.2 x hm) eval) (retain_types _ _)

end DanaCore
