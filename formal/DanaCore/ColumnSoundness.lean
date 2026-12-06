import DanaCore.ReleaseSoundness
import DanaCore.ReductionSoundness

namespace DanaCore

theorem mapped_index {α β : Type} {xs : List α} {ys : List β} {f : α → Except Code β}
    (run : xs.mapM f = .ok ys) (i : Nat) (x y) (hx : xs[i]? = some x) (hy : ys[i]? = some y) :
    f x = .ok y := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨b,h,run⟩ := ok_bind run
    obtain ⟨bs,tail,run⟩ := ok_bind run
    cases run
    cases i with
    | zero => cases hx; cases hy; exact h
    | succ i => exact ih tail i hx hy

theorem aligned_indexed {α : Type} (field : α → Field) (compute : α × Nat → Except Code Value)
    (xs : List α) (ys start) (run : (xs.zipIdx start).mapM compute = .ok ys)
    (each : ∀ x j, (x,j) ∈ xs.zipIdx start → ∀ v, compute (x,j) = .ok v → valueAt (field x).ty v) :
    aligned (xs.map field) ys := by
  induction xs generalizing ys start with
  | nil => cases run; simp [aligned]
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.mapM_cons] at run
    rw [List.zipIdx_cons] at each
    obtain ⟨v,h,run⟩ := ok_bind run
    obtain ⟨vs,tail,run⟩ := ok_bind run
    cases run
    exact aligned_cons.mpr ⟨each _ _ List.mem_cons_self _ h,
      ih _ _ tail (fun a j m => each a j (List.mem_cons_of_mem _ m))⟩

theorem column_typed {α : Type} (t rows arg) (ops : List α) (args subset x j e)
    (typed : typedBag t rows) (run : rows.mapM (arguments t.names arg ops) = .ok args)
    (sub : subset ⊆ args) (atIndex : (x,j) ∈ ops.zipIdx)
    (expr : arg x = some e) (valid : validExpr t.fields e = true) :
    ∀ v ∈ column subset j, conforms e.ty v := by
  intro v hv
  obtain ⟨vs,mem,hv⟩ := List.mem_filterMap.mp hv
  obtain ⟨r,hr,eval⟩ := mapped_ok run vs (sub mem)
  have idx : ops[j]? = some x := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp atIndex).2
  unfold arguments at eval
  have ok := mapped_index eval j x v idx hv
  rw [expr,argument] at ok
  obtain ⟨value,h,ok⟩ := ok_bind ok
  cases ok
  have sound := row_expression (typed.2 r hr) valid
  rw [h] at sound
  exact (show valueAt e.ty value from sound).2

theorem group_schema (t ns keys rows k) (typed : typedBag t rows)
    (lookup : ns.mapM t.lookup = .ok keys) (mem : k ∈ groupKeys t.names ns rows) : aligned keys k := by
  unfold groupKeys at mem
  split at mem
  · rename_i empty
    simp at empty mem
    subst ns k
    cases lookup
    simp [aligned]
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (firstPer_subset _ _ _ mem)
  obtain ⟨names,valid⟩ := lookup_all _ _ _ lookup
  rw [← names]
  exact projection_sound _ _ _ (typed.2 r hr) valid

theorem reduction_value {a t ty xs v} (check : Agg.checkedType a t = .ok ty)
    (run : reduce a ty.base xs = .ok v) (valid : ∀ e, a.arg = some e → ∀ x ∈ xs, conforms e.ty x) :
    conforms ty v := by
  have sound := reduction_sound _ _ _ _ check valid
  rw [run] at sound
  exact sound

theorem summary_preserves (j ns aggs) : preservesSchema (.summarize j ns aggs) := by
  intro p i ctx out inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨t,h,check⟩ := ok_bind check
  obtain ⟨q,rows,hq,rfl,hx,typed⟩ := prior j t h
  unfold summaryType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨d,_,check⟩ := ok_bind check
  obtain ⟨keys,lookup,check⟩ := ok_bind check
  obtain ⟨_,allowed,check⟩ := ok_bind check
  cases check
  simp [require] at allowed
  simp only [evalPlan,hq,hx] at run
  change summarize q.ty ns aggs rows = .ok ys at run
  unfold summarize at run
  obtain ⟨args,eval,run⟩ := ok_bind run
  intro y mem
  obtain ⟨⟨k,rs⟩,part,compute⟩ := mapped_ok run y mem
  obtain ⟨_,hk,eq⟩ := List.mem_map.mp part
  cases eq
  obtain ⟨values,result,compute⟩ := ok_bind compute
  cases compute
  apply aligned_relabel _ (retain_types _ _)
  apply aligned_append
  · exact aligned_relabel (group_schema _ _ _ _ _ typed lookup hk) (by simp [Function.comp_def])
  apply aligned_indexed _ _ _ _ _ result
  intro pair idx member v computed
  obtain ⟨name,a⟩ := pair
  have inList : (name,a) ∈ aggs := List.mem_of_getElem? (List.mem_zipIdx_iff_le_and_getElem?_sub.mp member).2
  have accepted := allowed name a inList
  unfold Agg.checkedType at accepted
  split at accepted <;> try contradiction
  rename_i valid
  have checked : a.checkedType q.ty = .ok a.output := by simp [Agg.checkedType,valid]
  unfold summaryValue at computed
  obtain ⟨payload,reduced,computed⟩ := ok_bind computed
  cases computed
  refine ⟨rfl,?_⟩
  apply reduction_value checked reduced
  intro e he
  apply column_typed _ _ _ _ _ _ _ _ _ typed eval _ member he
  · simpa [he] using (Bool.and_eq_true_iff.mp valid).2
  · intro vs hv
    obtain ⟨⟨r,vs⟩,hm,rfl⟩ := List.mem_map.mp hv
    exact (List.of_mem_zip (List.mem_filter.mp hm).1).2

theorem optional_index (ty : ScalarTy) (xs : List Payload) (i : Nat)
    (valid : ∀ x ∈ xs, conforms ty x) : conforms ⟨ty.base,true⟩ (xs[i]?.getD .none) := by
  cases eq : xs[i]? with
  | none => rfl
  | some v => exact optional_lift (valid v (List.mem_of_getElem? eq)) (fun _ => rfl)

theorem window_payload (w t k rank xs) (allowed : Win.allowed t w)
    (values : ∀ e, w.arg = some e → ∀ x ∈ xs, conforms e.ty x) :
    safeResult (conforms w.output) (windowPayload w k rank xs) := by
  cases w <;> simp only [Win.allowed,Win.arg,Bool.and_eq_true,Option.all_some] at allowed <;>
    simp only [windowPayload,Win.output]
  case rowNumber => unfold intResult; split <;> simp_all [safeResult,conforms]
  case rank => unfold intResult; split <;> simp_all [safeResult,conforms]
  case lag e =>
    change conforms _ (if k == 0 then .none else (xs.take (k+1))[k-1]?.getD .none)
    split
    · rfl
    · exact optional_index _ _ _ (fun x h => values e rfl x (List.mem_of_mem_take h))
  case lead e =>
    exact optional_index _ _ _ (values e rfl)
  case runningSum e =>
    have checked : (Agg.sum e).checkedType t = .ok (Agg.sum e).output := by
      simp [Agg.checkedType,Agg.arg,allowed.1,allowed.2]
    apply reduction_sound _ _ _ _ checked
    intro expr eq x hx
    cases eq
    exact values _ rfl x (List.mem_of_mem_take hx)
  case rollingMean e n =>
    have checked : (Agg.mean e).checkedType t = .ok (Agg.mean e).output := by
      simp [Agg.checkedType,Agg.arg,allowed.1,allowed.2.2]
    apply reduction_sound _ _ _ _ checked
    intro expr eq x hx
    cases eq
    exact values _ rfl x (List.mem_of_mem_take (List.mem_of_mem_drop hx))

theorem safe_value {P : α → Prop} {x v} (safe : safeResult P x) (ok : x = .ok v) : P v := by
  rw [ok] at safe
  exact safe

theorem window_preserves (j ns orders wins) : preservesSchema (.window j ns orders wins) := by
  intro p i ctx out inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨t,h,check⟩ := ok_bind check
  obtain ⟨q,rows,hq,rfl,hx,typed⟩ := prior j t h
  unfold windowType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,allowed,check⟩ := ok_bind check
  cases check
  simp [require] at allowed
  simp only [evalPlan,hq,hx] at run
  change windowRows q.ty ns orders wins rows = .ok ys at run
  unfold windowRows at run
  obtain ⟨args,eval,run⟩ := ok_bind run
  intro y mem
  obtain ⟨⟨r,num⟩,hr,compute⟩ := mapped_ok run y mem
  obtain ⟨_,result,compute⟩ := ok_bind compute
  cases compute
  have row := typed.2 r (List.mem_of_getElem? (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2)
  apply aligned_append row
  apply aligned_indexed _ _ _ _ _ result
  intro pair idx member v computed
  obtain ⟨name,w⟩ := pair
  have inList : (name,w) ∈ wins := List.mem_of_getElem? (List.mem_zipIdx_iff_le_and_getElem?_sub.mp member).2
  have accepted := allowed name w inList
  unfold windowValue at computed
  obtain ⟨payload,reduced,computed⟩ := ok_bind computed
  cases computed
  refine ⟨rfl,?_⟩
  apply safe_value _ reduced
  apply window_payload _ _ _ _ _ accepted
  intro e he
  apply column_typed _ _ _ _ _ _ _ _ _ typed eval _ member he
  · simpa [he] using (Bool.and_eq_true_iff.mp accepted).1
  · intro vs hv
    obtain ⟨_,_,eq⟩ := List.mem_filterMap.mp hv
    exact List.mem_of_getElem? eq

end DanaCore
