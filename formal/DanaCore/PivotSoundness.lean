import DanaCore.AssignmentSoundness

namespace DanaCore

theorem filtered_projection (t row) (pred : String → Bool) (unique : t.names.Nodup)
    (typed : rowConforms t row) :
    aligned (t.fields.filter fun f => pred f.name) (project t.names (t.names.filter pred) row) := by
  unfold TableTy.names
  rw [List.filter_map]
  exact projection_sound t row _ typed (fun f h => unique_lookup t unique f (List.mem_filter.mp h).1)

theorem single_projection (t row n f) (typed : rowConforms t row) (lookup : t.lookup n = .ok f) :
    ∃ v, project t.names [n] row = [v] ∧ valueAt f.ty v := by
  obtain ⟨v,h,hv⟩ := lookup_value typed lookup
  exact ⟨v,by simp [project,h],hv⟩

theorem spread_typed (t keep n v rows f k c) (typed : typedBag t rows) (lookup : t.lookup v = .ok f) :
    valueAt ⟨f.ty.base,true⟩ (spreadCell t keep n v rows ⟨f.ty.base,true⟩ k c) := by
  unfold spreadCell
  refine ⟨rfl,?_⟩
  generalize eq : rows.find? _ = hit
  cases hit with
  | none => rfl
  | some row =>
    have mem := List.mem_of_find?_eq_some eq
    obtain ⟨x,h,_,valid⟩ := single_projection _ _ _ _ (typed.2 row mem) lookup
    simp only [Option.bind_some,h,List.head?_cons,Option.map_some,Option.getD_some]
    exact optional_lift valid (fun _ => rfl)

theorem aligned_map (xs : List α) (field : α → Field) (value : α → Value)
    (valid : ∀ x ∈ xs, valueAt (field x).ty (value x)) :
    aligned (xs.map field) (xs.map value) := by
  induction xs with
  | nil => simp [aligned]
  | cons x xs ih =>
    exact aligned_cons.mpr ⟨valid _ List.mem_cons_self,ih fun y h => valid y (List.mem_cons_of_mem _ h)⟩

theorem wider_preserves (j n v cols) : preservesSchema (.wider j n v cols) := by
  intro p i ctx out inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨t,h,check⟩ := ok_bind check
  obtain ⟨q,rows,hq,rfl,hx,typed⟩ := prior j t h
  unfold widerType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨f,lookup,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hq,hx] at run
  change wider q.ty n v cols rows = .ok ys at run
  unfold wider at run
  rw [lookup] at run
  obtain ⟨_,eq,run⟩ := ok_bind run
  cases eq
  obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  intro y mem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (firstPer_subset _ _ _ hk)
  apply aligned_relabel _ (retain_types _ _)
  apply aligned_append
  · exact aligned_relabel (filtered_projection _ _ (fun x => x != n && x != v) typed.1 (typed.2 row hr))
      (by simp [Function.comp_def])
  · exact aligned_map _ _ _ (fun c _ => spread_typed _ _ _ _ _ _ _ c typed lookup)

theorem longer_preserves (j cols n v) : preservesSchema (.longer j cols n v) := by
  intro p i ctx out inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨t,h,check⟩ := ok_bind check
  obtain ⟨q,rows,hq,rfl,hx,typed⟩ := prior j t h
  unfold longerType at check
  split at check <;> try contradiction
  obtain ⟨first,_,check⟩ := ok_bind check
  obtain ⟨stacked,found,check⟩ := ok_bind check
  obtain ⟨_,types,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp [require] at types
  simp only [evalPlan,hq,hx] at run
  cases run
  intro y mem
  obtain ⟨row,hr,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  obtain ⟨names,lookups⟩ := lookup_all _ _ _ found
  rw [← names] at hc
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hc
  obtain ⟨x,hx,hv⟩ := single_projection _ _ _ _ (typed.2 row hr) (lookups f hf)
  rw [hx,List.append_assoc]
  apply aligned_relabel _ (retain_types _ _)
  apply aligned_append
  · exact aligned_relabel (filtered_projection _ _ (fun z => !cols.contains z) typed.1 (typed.2 row hr))
      (by simp [Function.comp_def])
  · have valid : valueAt first.ty x := types f hf ▸ hv
    exact aligned_cons.mpr ⟨⟨rfl,rfl⟩,aligned_cons.mpr ⟨valid,by simp [aligned]⟩⟩

end DanaCore
