import DanaCore.Eval

namespace DanaCore

def rowConforms (t : TableTy) (r : List Value) : Prop :=
  r.length = t.fields.length ∧ ∀ pair ∈ t.fields.zip r, pair.2.ty = pair.1.ty ∧ conforms pair.1.ty pair.2.payload

def scalarOutcome (t : ScalarTy) : Except Code Payload → Prop
  | .ok v => conforms t v
  | .error e => e = .arithmetic ∨ e = .validation

theorem int_sound (n : Int) (optional : Bool) :
    scalarOutcome ⟨.int,optional⟩ (intResult n) := by
  unfold intResult
  split <;> simp_all [scalarOutcome,conforms]

theorem decimal_sound (n : Int) (optional : Bool) :
    scalarOutcome ⟨.decimal,optional⟩ (decimalResult n) := by
  unfold decimalResult
  split <;> simp_all [scalarOutcome,conforms]

theorem float_encoding (bits sign : Nat) (bound : bits < 2047 * 2^52)
    (signOK : sign = 0 ∨ (sign = 2^63 ∧ bits ≠ 0)) :
    let b := UInt64.ofNat (sign+bits)
    b.toNat / 2^52 % 2048 < 2047 ∧ b.toNat ≠ 2^63 := by
  change ((sign+bits) % 2^64) / 2^52 % 2048 < 2047 ∧ (sign+bits) % 2^64 ≠ 2^63
  omega

theorem float_sound (a b : Int) (optional : Bool) :
    scalarOutcome ⟨.float,optional⟩ (floatResult a b) := by
  unfold floatResult
  split
  · exact Or.inl rfl
  simp only
  split
  · exact Or.inl rfl
  exact ⟨rfl,float_encoding _ _ (by omega) (by split <;> simp_all)⟩

theorem int_progress (n : Int) (lo : -(2^63) ≤ n) (hi : n < 2^63) :
    intResult n = .ok (.int n) := by unfold intResult; split <;> simp_all

theorem decimal_progress (n : Int) (bound : n.natAbs < 2^127) :
    decimalResult n = .ok (.decimal n) := by simp [decimalResult,bound]

theorem present_lift {b v} (h : conforms ⟨b,false⟩ v) : conforms ⟨b,true⟩ v := by
  cases v <;> simp_all [conforms]

theorem unary_sound {op t out x} (typed : unaryType op t = some out) (input : conforms t x) :
    scalarOutcome out (unary op x) := by
  obtain ⟨b,opt⟩ := t
  unfold unaryType at typed
  split at typed <;> cases typed
  all_goals rename_i h
  all_goals simp only at h
  all_goals subst b
  all_goals cases x <;> simp [conforms] at input
  all_goals simp only [unary]
  all_goals try simp only [int_sound,float_sound]
  all_goals try split
  all_goals simp [scalarOutcome,conforms] <;> try assumption


  · simp_all
  · unfold scale
    omega

theorem arithmetic_sound {op b a c x y}
    (arith : op = Binary.add ∨ op = .sub ∨ op = .mul ∨ op = .div)
    (num : numeric b = true) (hx : conforms ⟨b,a⟩ x) (hy : conforms ⟨b,c⟩ y) :
    scalarOutcome ⟨b,a || c⟩ (binary op x y) := by
  have bases : b = .int ∨ b = .decimal ∨ b = .float := by simpa [numeric] using num
  rcases bases with rfl|rfl|rfl <;> cases x <;> simp [conforms] at hx
  all_goals cases y <;> simp [conforms] at hy
  all_goals rcases arith with rfl|rfl|rfl|rfl
  all_goals simp only [binary,arithmetic,int_sound,decimal_sound,float_sound]
  all_goals try split
  all_goals try simp only [int_sound,decimal_sound]
  all_goals first | exact Or.inl rfl | simp_all [scalarOutcome,conforms]

theorem optional_lift {b a c v} (h : conforms ⟨b,a⟩ v) (lift : a = true → c = true) :
    conforms ⟨b,c⟩ v := by
  cases v <;> simp_all [conforms]

theorem binary_sound {op t u out x y} (typed : binaryType op t u = some out)
    (hx : conforms t x) (hy : conforms u y) :
    scalarOutcome out (binary op x y) := by
  obtain ⟨b,a⟩ := t
  obtain ⟨d,c⟩ := u
  have eq : b = d := by
    by_cases h : b = d
    · exact h
    · simp [binaryType,h] at typed
  subst d
  cases op <;> simp [binaryType] at typed
  all_goals first | subst out | obtain ⟨h,rfl⟩ := typed
  case mul | div | add | sub =>
    exact arithmetic_sound (by simp) (by assumption) hx hy
  case eq | ne => simp [binary,scalarOutcome,conforms]
  case default =>
    cases x <;> simp [binary,scalarOutcome,conforms] at * <;> assumption
  case lt | le | gt | ge =>
    unfold binary
    split <;> simp_all [scalarOutcome,conforms]
  case and | or =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    cases x <;> simp [conforms] at hx
    cases y <;> simp [conforms] at hy
    simp [binary,scalarOutcome,conforms]
  case contains =>
    subst b
    cases x <;> simp [conforms] at hx
    all_goals cases y <;> simp [conforms] at hy
    all_goals simp_all [binary,scalarOutcome,conforms]

end DanaCore
