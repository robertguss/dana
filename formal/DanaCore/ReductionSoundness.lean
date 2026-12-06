import DanaCore.ExpressionSoundness

namespace DanaCore

theorem ratio_sound (b root x y nullable) (num : numeric b = true) (positive : y > 0) :
    safeResult (conforms ⟨b,nullable⟩) (finishRatio b root x y) := by
  unfold finishRatio
  rw [ite_eq_right (by omega)]
  apply scalar_safe
  cases b <;> simp [numeric] at num
  · exact int_sound (x.tdiv scale) nullable
  · exact decimal_sound (if root then Int.ofNat (roundRoot x.toNat y.toNat) else roundEven x y) nullable
  · dsimp only
    split
    · exact float_sound x y nullable
    · apply float_sound

theorem quantile_indices (n : Nat) (p : Int) (hn : 0 < n) (lo : 0 ≤ p) (hi : p ≤ scale) :
    let k := ((n : Int)-1)*p
    let j := (k/scale).toNat
    j < n ∧ j+(if k%scale == 0 then 0 else 1) < n := by
  have bound : 0 ≤ (n : Int)-1 := by omega
  have a := Int.mul_nonneg bound lo
  have b := Int.mul_le_mul_of_nonneg_left hi bound
  unfold scale at *
  dsimp
  split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega

theorem dispersion_sound (b root ns) (num : numeric b = true) :
    safeResult (conforms ⟨b,true⟩) (dispersion b root ns) := by
  unfold dispersion
  dsimp only
  split
  · exact rfl
  rename_i h
  apply ratio_sound _ _ _ _ _ num
  apply Int.mul_pos (Int.mul_pos (by omega) (by omega))
  split <;> try decide
  split
  · exact Int.pow_pos (by decide)
  · decide

end DanaCore

namespace DanaCore

def numericValues (xs : List Payload) := ∀ x ∈ xs, safeResult (fun _ => True) (units x)

theorem quantile_sound (b p xs) (num : numeric b = true) (valid : numericValues xs)
    (nonempty : 0 < xs.length) (lo : 0 ≤ p) (hi : p ≤ scale) :
    safeResult (conforms ⟨b,true⟩) (quantile b p xs) := by
  have atIndex (j : Nat) (hj : j < xs.length) :
      safeResult (fun _ => True) (units (xs[j]?.getD .none)) := by
    rw [List.getElem?_eq_getElem hj]
    exact valid _ (List.getElem_mem _)
  obtain ⟨l,r⟩ := quantile_indices xs.length p nonempty lo hi
  unfold quantile
  apply safeBind (atIndex _ l)
  intro _ _
  apply safeBind (atIndex _ r)
  intro _ _
  exact ratio_sound _ _ _ _ _ num (by decide)

theorem sorted_quantile (b p xs) (num : numeric b = true) (valid : numericValues xs)
    (lo : 0 ≤ p) (hi : p ≤ scale) :
    safeResult (conforms ⟨b,true⟩)
      (if xs.isEmpty then .ok .none else quantile b p (sortedValues xs)) := by
  split
  · exact rfl
  rename_i nonempty
  apply quantile_sound _ _ _ num _ _ lo hi
  · intro x hx
    exact valid x ((List.mergeSort_perm _ _).mem_iff.mp hx)
  · simp [sortedValues]
    apply List.length_pos_iff.mpr; simpa using nonempty

theorem present_numeric (t : ScalarTy) (xs : List Payload) (num : numeric t.base = true)
    (valid : ∀ x ∈ xs, conforms t x) : numericValues (xs.filter (· != .none)) := by
  intro x hx
  obtain ⟨member,present⟩ := List.mem_filter.mp hx
  specialize valid x member
  cases x <;> simp_all [numeric,conforms,units,safeResult]

theorem extrema_sound (t : ScalarTy) (xs : List Payload) (valid : ∀ x ∈ xs, conforms t x) :
    let ys := sortedValues (xs.filter (· != .none))
    conforms ⟨t.base,true⟩ (ys.headD .none) ∧ conforms ⟨t.base,true⟩ (ys.getLast?.getD .none) := by
  let ys := sortedValues (xs.filter (· != .none))
  have good (x) (hx : x ∈ ys) : conforms ⟨t.base,true⟩ x := by
    have mem := (List.mergeSort_perm _ _).mem_iff.mp hx
    exact optional_lift (valid x (List.mem_filter.mp mem).1) (fun _ => rfl)
  change conforms _ (ys.headD .none) ∧ conforms _ (ys.getLast?.getD .none)
  cases h : ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons x rest =>
    rw [h] at good
    rw [List.getLast?_eq_some_getLast (by simp)]
    exact ⟨good x List.mem_cons_self,good _ (List.getLast_mem _)⟩

end DanaCore

namespace DanaCore

theorem statistic_numeric (b) : numeric (statisticBase b) = true := by
  unfold statisticBase
  split <;> rfl

theorem reduction_sound (a t ty xs) (checked : Agg.checkedType a t = .ok ty)
    (values : ∀ e, a.arg = some e → ∀ x ∈ xs, conforms e.ty x) :
    safeResult (conforms ty) (reduce a ty.base xs) := by
  unfold Agg.checkedType at checked
  split at checked
  · rename_i accepted
    cases checked
    have allowed := (Bool.and_eq_true_iff.mp accepted).1
    cases a <;> simp only [Agg.allowed,Bool.and_eq_true,decide_eq_true_eq] at allowed <;>
      simp only [reduce,Agg.output]
    case count => rw [intResult]; split <;> simp_all [safeResult,conforms]
    case countDistinct => rw [intResult]; split <;> simp_all [safeResult,conforms]
    case countIf => rw [intResult]; split <;> simp_all [safeResult,conforms]
    case min e => exact (extrema_sound e.ty xs (values e rfl)).1
    case max e => exact (extrema_sound e.ty xs (values e rfl)).2
    case sum e =>
      apply safeBind (safeMap (present_numeric e.ty xs allowed.2 (values e rfl)))
      exact fun _ _ => ratio_sound _ _ _ _ _ allowed.2 (by decide)
    case mean e =>
      split
      · exact rfl
      rename_i nonempty
      apply safeBind (safeMap (present_numeric e.ty xs allowed.2 (values e rfl)))
      intro _ _
      apply ratio_sound _ _ _ _ _ (statistic_numeric _)
      simp only [List.isEmpty_iff] at nonempty
      have pos := List.length_pos_iff.mpr nonempty
      omega
    case variance e =>
      apply safeBind (safeMap (present_numeric e.ty xs allowed.2 (values e rfl)))
      exact fun _ _ => dispersion_sound _ _ _ (statistic_numeric _)
    case stddev e =>
      apply safeBind (safeMap (present_numeric e.ty xs allowed.2 (values e rfl)))
      exact fun _ _ => dispersion_sound _ _ _ (statistic_numeric _)
    case median e =>
      exact sorted_quantile _ _ _ (statistic_numeric _) (present_numeric e.ty xs allowed.2 (values e rfl))
        (by decide) (by decide)
    case percentile e p =>
      exact sorted_quantile _ _ _ (statistic_numeric _) (present_numeric e.ty xs allowed.1.1.2 (values e rfl))
        allowed.1.2 allowed.2
  · cases checked

end DanaCore
