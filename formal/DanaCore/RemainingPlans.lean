import DanaCore.CurrentPlans

namespace DanaCore

def renamed (pairs : List (String × String)) (n : String) :=
  ((pairs.find? (·.2 == n)).map Prod.fst).getD n

theorem mapped_injective {xs : List α} {f : α → β} (unique : (xs.map f).Nodup)
    {x y} (hx : x ∈ xs) (hy : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hx with rfl|mx <;> rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨y,hy,eq.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨x,mx,eq⟩))
    · exact ih tail mx hy

theorem rename_pair {pairs : List (String × String)} (unique : (pairs.map Prod.snd).Nodup)
    {n m} (mem : (m,n) ∈ pairs) : renamed pairs n = m := by
  unfold renamed
  cases h : pairs.find? (·.2 == n) with
  | none =>
    have no := List.find?_eq_none.mp h _ mem
    simp at no
  | some pair =>
    have eq := mapped_injective unique (List.mem_of_find?_eq_some h) mem
      (by simpa using List.find?_some h)
    simp [eq]

theorem rename_inverse {pairs : List (String × String)} {ns : List String} (distinct : (pairs.map Prod.snd).Nodup)
    (sub : pairs.map Prod.snd ⊆ ns) (unique : (ns.map (renamed pairs)).Nodup)
    {n} (mem : n ∈ ns) : (pairs.lookup (renamed pairs n)).getD (renamed pairs n) = n := by
  cases h : pairs.lookup (renamed pairs n) with
  | some old =>
    have pair : (renamed pairs n,old) ∈ pairs := by
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
      conv => lhs; rw [eq]
      exact List.mem_append_right _ List.mem_cons_self
    exact mapped_injective unique (sub (List.mem_map_of_mem pair)) mem (rename_pair distinct pair)
  | none =>
    change renamed pairs n = n
    unfold renamed at *
    cases found : pairs.find? (·.2 == n) with
    | none => rfl
    | some pair =>
      rw [found] at h
      have no := List.lookup_eq_none_iff.mp h _ (List.mem_of_find?_eq_some found)
      simp at no

theorem rename_current (j pairs) : preservesCurrent (.rename j pairs) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,_,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,labels,check⟩ := ok_bind check
  obtain ⟨_,labels,_⟩ := ok_bind labels
  cases check
  simp only [evalPlan,lookup] at run
  cases run
  have unique : ((prior j).ty.names.map (renamed pairs)).Nodup := by
    simpa [TableTy.names,Function.comp_def,renamed] using typed.1
  apply current_of_members
  intro f hf active
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  have inv := rename_inverse (labels_unique labels) (label_names labels) unique (List.mem_map_of_mem hx)
  simp only [planDeps]
  unfold renamed at inv
  rw [inv]
  apply carries_origins (field_current valid.keys.1 valid.good hx active)
  intro o ho
  exact ⟨_,List.mem_mergeSort.mpr (List.mem_eraseDups.mpr (List.mem_map_of_mem ho)),rfl⟩

theorem distinct_current (j) : preservesCurrent (.distinct j) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  apply selected_current parents h rfl rfl run
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  have eq : (Op.distinct j != Op.distinct j) = false := by
    change (!(j == j)) = false
    simp
  exact ⟨x,hx,by simp [eq],by simp [eq]⟩

theorem dedupe_current (j ns) : preservesCurrent (.dedupe j ns) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup,← ty] at run
  cases run
  have size := (congrArg List.length (retained_rows (project (prior j).ty.names ns) (prior j).rows)).symm
  rw [List.length_map] at size
  apply current_of_members
  intro f hf active
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  rw [← ty] at hx
  split at active
  · rename_i restored
    rw [ite_eq_left restored]
    have cert := (Bool.and_eq_true_iff.mp restored).2
    have proof := recovered_carries valid hx cert
    exact reindex_carries size ⟨proof.1,proof.2⟩
  · rename_i unchanged
    rw [ite_eq_right unchanged]
    exact reindex_carries size (selection_carries (field_current valid.keys.1 valid.good hx active)
      (selected_sublist (first_sublist _ _)))

end DanaCore

namespace DanaCore

theorem mask_size (t drop cols aggs flags rows) :
    (maskRows t drop cols aggs flags rows).length = (maskIndices drop flags rows).length := by
  unfold maskRows maskIndices
  generalize rows.zipIdx = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨r,g⟩ := x
    cases h : drop && flags.any (fun xs => xs[g]?.getD false) <;>
      simp only [List.filterMap_cons,List.filter_cons,h,Bool.not_false,Bool.not_true,ite_true,
        Bool.false_eq_true,ite_false,List.length_cons,ih]

theorem summary_parent {p ctx j q base ns aggs} (checked : check p ctx = .ok ())
    (plan : p.plans[j]? = some q) (summary : q.op = .summarize base ns aggs) (i : Nat) (lt : j < i) :
    ∃ t, priorTy p i base = .ok t := by
  have inferred : inferPlan p j q.op ctx = .ok q.ty := (graph_checked checked).2 (q,j)
    (by simp [List.mem_zipIdx_iff_le_and_getElem?_sub,plan])
  obtain ⟨_,_,raw,_⟩ := inferred_raw inferred
  rw [summary] at raw
  simp only [inferRaw] at raw
  obtain ⟨t,h,_⟩ := ok_bind raw
  unfold priorTy at h ⊢
  rw [List.getElem?_take] at h ⊢
  by_cases small : base < j
  · rw [ite_eq_left (Nat.lt_trans small lt)]
    exact ⟨t,by simpa [small] using h⟩
  · simp [small] at h

theorem suppression_current (p i ctx inputs bags j q c tags coarser k person drop cols out ys prior)
    (checked : check p ctx = .ok ()) (parents : lineageParents p inputs i bags prior)
    (h : (p.plans.take i)[j]? = some q)
    (check : suppressionType p q c tags coarser k person drop cols = .ok out)
    (run : suppress p bags j k person drop cols = .ok ys) :
    currentFields out.fields ys (suppressedDeps p prior j k person drop) := by
  obtain ⟨ty,found⟩ := prior_found h
  obtain ⟨_,_,_,same,hx,valid⟩ := parents j _ ty
  unfold suppress at run
  rw [found] at run
  dsimp only at run
  split at run <;> try contradiction
  rename_i base ns aggs summary
  have lt : j < i := by
    rw [List.getElem?_take] at h
    split at h <;> first | assumption | contradiction
  obtain ⟨_,hb⟩ := summary_parent checked found summary i lt
  obtain ⟨_,pb,rfl,tb,xb,_⟩ := parents base _ hb
  obtain ⟨d,fields⟩ := suppression_fields _ _ _ _ _ _ _ _ _ _ _ _ _ summary check
  simp only [hx,pb,xb,Option.map_some,← tb,← same] at run
  obtain ⟨flags,computed,run⟩ := ok_bind run
  cases run
  rw [fields,← same]
  simp only [suppressedDeps,found,Option.map_some,summary,computed]
  apply current_of_members
  intro f hf active
  obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hm
  exact reindex_carries (mask_size _ _ _ _ _ _)
    (selection_carries (field_current (f := x) valid.keys.1 valid.good mem active) (selected_sublist List.filter_sublist))

theorem groups_current (j k person mode) : preservesCurrent (.groups j k person mode) := by
  intro p i ctx t inputs bags perms macs ys prior checked parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  exact suppression_current _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked parents h check run

theorem cells_current (j k person cols) : preservesCurrent (.cells j k person cols) := by
  intro p i ctx t inputs bags perms macs ys prior checked parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  exact suppression_current _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked parents h check run

end DanaCore
