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

theorem date_sound (n : Int) (optional : Bool) :
    scalarOutcome ⟨.date,optional⟩ (dateResult n) := by
  unfold dateResult
  split <;> simp_all [scalarOutcome,conforms]

theorem timestamp_sound (n : Int) (optional : Bool) :
    scalarOutcome ⟨.timestamp,optional⟩ (timestampResult n) := by
  unfold timestampResult
  split <;> simp_all [scalarOutcome,conforms]

theorem duration_sound (n : Int) (optional : Bool) :
    scalarOutcome ⟨.duration,optional⟩ (durationResult n) := by
  unfold durationResult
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

theorem calendarYear_upper (day : Int) (k lo hi : Nat) (hlo : lo ≤ hi) :
    calendarYear day k lo hi ≤ hi := by
  induction k generalizing lo hi with
  | zero => exact hlo
  | succ k ih =>
    unfold calendarYear; dsimp only; split
    · exact ih ((lo + hi) / 2) hi (by omega)
    · exact Nat.le_trans (ih lo ((lo + hi) / 2) (by omega)) (by omega)

theorem calendarYear_lower (day : Int) (k lo hi : Nat)
    (h1 : 1 ≤ lo) (hlo : lo ≤ hi) (hle : yearStart lo ≤ day) :
    1 ≤ calendarYear day k lo hi ∧ yearStart (calendarYear day k lo hi) ≤ day := by
  induction k generalizing lo hi with
  | zero => exact ⟨h1,hle⟩
  | succ k ih =>
    unfold calendarYear; dsimp only; split
    · rename_i hmid; exact ih ((lo + hi) / 2) hi (by omega) (by omega) hmid
    · exact ih lo ((lo + hi) / 2) h1 (by omega) hle

theorem calendarMonth_bounds (ls : List Nat) (m d : Nat) :
    (calendarMonth ls m d).1 ≤ m + ls.length ∧ (calendarMonth ls m d).2 ≤ d := by
  induction ls generalizing m d with
  | nil => unfold calendarMonth; exact ⟨by omega,Nat.le_refl _⟩
  | cons len rest ih =>
    unfold calendarMonth; split
    · exact ⟨by simp,Nat.le_refl _⟩
    · obtain ⟨hm,hd⟩ := ih (m + 1) (d - len)
      exact ⟨by simp; omega,by omega⟩

theorem calendar_parts_bound {d : Int} (lo : -719162 ≤ d) (hi : d ≤ 2932896) :
    (calendar d).1 ≤ 10000 ∧ (calendar d).2.1 ≤ 12 ∧ (calendar d).2.2 ≤ 3652060 := by
  unfold calendar; dsimp only
  have h1 : yearStart 1 = -719162 := by decide
  have hyhi : calendarYear d 14 1 10000 ≤ 10000 := calendarYear_upper d 14 1 10000 (by omega)
  obtain ⟨hy1,hyle⟩ := calendarYear_lower d 14 1 10000 (by omega) (by omega) (by rw [h1]; exact lo)
  have hys1 : -719162 ≤ yearStart (calendarYear d 14 1 10000) := by
    unfold yearStart; dsimp only
    have : 0 ≤ Int.ofNat (365 * (calendarYear d 14 1 10000 - 1) + (calendarYear d 14 1 10000 - 1) / 4 -
        (calendarYear d 14 1 10000 - 1) / 100 + (calendarYear d 14 1 10000 - 1) / 400) := Int.natCast_nonneg _
    omega
  obtain ⟨hm,hd⟩ := calendarMonth_bounds
    [31,(yearStart (calendarYear d 14 1 10000 + 1) - yearStart (calendarYear d 14 1 10000) - 337).toNat,31,30,31,30,31,31,30,31,30]
    1 (d - yearStart (calendarYear d 14 1 10000) + 1).toNat
  simp only [List.length_cons,List.length_nil] at hm
  refine ⟨hyhi,by omega,by omega⟩

private theorem step_carry_bound {m k : Nat} (hm : m < 2^52) (hk52 : k ≤ 52) :
    m - m % 2^k + 2^k ≤ 2^52 := by
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have hdvd : 2^k * 2^(52 - k) = 2^52 := by rw [← Nat.pow_add,Nat.add_sub_of_le hk52]
  have hdiv : m / 2^k < 2^(52 - k) := by
    rw [Nat.div_lt_iff_lt_mul hpos,Nat.mul_comm,hdvd]; exact hm
  have hmul : 2^k * (m / 2^k) + m % 2^k = m := Nat.div_add_mod m (2^k)
  have hle : 2^k * (m / 2^k + 1) ≤ 2^k * 2^(52 - k) := Nat.mul_le_mul_left _ hdiv
  rw [Nat.mul_add,Nat.mul_one,hdvd] at hle
  omega

theorem floatRoundInt_sound (up : Bool) {b : UInt64}
    (fin : b.toNat / 2^52 % 2048 < 2047) (nz : b.toNat ≠ 2^63) :
    let out := floatRoundInt up b
    out.toNat / 2^52 % 2048 < 2047 ∧ out.toNat ≠ 2^63 := by
  unfold floatRoundInt
  dsimp only
  split
  · exact ⟨fin,nz⟩
  · split
    · split
      · decide
      · split <;> split <;> decide
    · split
      · exact ⟨fin,nz⟩
      · rename_i hge hlt hrem
        have he1 : 1023 ≤ b.toNat / 2^52 % 2048 := by omega
        have he2 : b.toNat / 2^52 % 2048 ≤ 1074 := by omega
        have hxb : b.toNat < 2^64 := b.toNat_lt
        have hm : b.toNat % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
        have hrem_le : b.toNat % 2^52 % 2^(1075 - b.toNat / 2^52 % 2048) ≤ b.toNat % 2^52 :=
          Nat.mod_le _ _
        have hcarry : b.toNat % 2^52 - b.toNat % 2^52 % 2^(1075 - b.toNat / 2^52 % 2048) +
            2^(1075 - b.toNat / 2^52 % 2048) ≤ 2^52 :=
          step_carry_bound hm (by omega)
        have hdecomp : b.toNat = (b.toNat / 2^63) * 2^63 + (b.toNat / 2^52 % 2048) * 2^52 + b.toNat % 2^52 := by
          omega
        split
        · change (b.toNat - b.toNat % 2^52 % 2^(1075 - b.toNat / 2^52 % 2048) +
              2^(1075 - b.toNat / 2^52 % 2048)) % 2^64 / 2^52 % 2048 < 2047 ∧
            (b.toNat - b.toNat % 2^52 % 2^(1075 - b.toNat / 2^52 % 2048) +
              2^(1075 - b.toNat / 2^52 % 2048)) % 2^64 ≠ 2^63
          omega
        · change (b.toNat - b.toNat % 2^52 % 2^(1075 - b.toNat / 2^52 % 2048)) % 2^64 / 2^52 % 2048 < 2047 ∧
            (b.toNat - b.toNat % 2^52 % 2^(1075 - b.toNat / 2^52 % 2048)) % 2^64 ≠ 2^63
          omega

theorem floatOrNone_sound (a b : Int) : conforms ⟨.float,true⟩ (floatOrNone a b) := by
  unfold floatOrNone
  have hs := float_sound a b true
  cases h : floatResult a b with
  | error _ => exact rfl
  | ok p =>
    rw [h] at hs
    cases p <;> simp [scalarOutcome,conforms] at hs ⊢
    exact hs

theorem parseIntCanon_sound (s : String) : conforms ⟨.int,true⟩ (parseIntCanon s) := by
  unfold parseIntCanon; dsimp only; split
  · exact rfl
  · split <;> simp_all [conforms]

theorem parseDecimalCanon_sound (s : String) : conforms ⟨.decimal,true⟩ (parseDecimalCanon s) := by
  unfold parseDecimalCanon; dsimp only; split
  · exact rfl
  · split <;> simp_all [conforms]

theorem parseFloatCanon_sound (s : String) : conforms ⟨.float,true⟩ (parseFloatCanon s) := by
  unfold parseFloatCanon; dsimp only; split
  · exact rfl
  · split
    · exact rfl
    · split
      · exact ⟨rfl,by decide⟩
      · split
        · exact rfl
        · split
          · exact ⟨rfl,by decide⟩
          · split
            · exact floatOrNone_sound _ _
            · exact floatOrNone_sound _ _

theorem parseBoolCanon_sound (s : String) : conforms ⟨.bool,true⟩ (parseBoolCanon s) := by
  unfold parseBoolCanon; split
  · exact rfl
  · split <;> exact rfl

theorem parseDateCanon_sound (s : String) : conforms ⟨.date,true⟩ (parseDateCanon s) := by
  unfold parseDateCanon; split
  · split <;> simp_all [conforms]
  · exact rfl

theorem parseTimestampCanon_sound (s : String) : conforms ⟨.timestamp,true⟩ (parseTimestampCanon s) := by
  unfold parseTimestampCanon; split
  · split <;> simp_all [conforms]
  · exact rfl

theorem unary_sound {op t out x} (typed : unaryType op t = some out) (input : conforms t x) :
    scalarOutcome out (unary op x) := by
  obtain ⟨b,opt⟩ := t
  cases x with
  | none =>
    simp [conforms] at input
    subst opt
    cases op <;> cases b <;> simp [unaryType] at typed
    all_goals first | subst out | obtain ⟨_,rfl⟩ := typed
    all_goals simp [unary,scalarOutcome,conforms]
  | int n =>
    simp [conforms] at input; obtain ⟨rfl,hlo,hhi⟩ := input
    cases op <;> simp [unaryType] at typed
    · subst out; exact int_sound (-n) opt
    · subst out; exact int_sound (if n < 0 then -n else n) opt
    · subst out; simp [unary,scalarOutcome,conforms,scale]; omega
    · subst out; exact float_sound _ _ opt
  | decimal n =>
    simp [conforms] at input; obtain ⟨rfl,hb⟩ := input
    cases op <;> simp [unaryType] at typed
    all_goals subst out
    · simp [unary,scalarOutcome,conforms]; exact hb
    · simp [unary,scalarOutcome,conforms]; exact hb
    · exact decimal_sound _ opt
    · exact decimal_sound _ opt
    · exact int_sound _ opt
    · exact float_sound _ _ opt
  | float bits =>
    simp [conforms] at input; obtain ⟨rfl,hfin,hnz⟩ := input
    cases op <;> simp [unaryType] at typed
    all_goals subst out
    · exact float_sound _ _ opt
    · simp [unary,scalarOutcome,conforms]
      change (bits.toNat % 2^63) % 2^64 / 2^52 % 2048 < 2047 ∧ (bits.toNat % 2^63) % 2^64 ≠ 2^63
      have := bits.toNat_lt; omega
    · exact ⟨rfl,floatRoundInt_sound false hfin hnz⟩
    · exact ⟨rfl,floatRoundInt_sound true hfin hnz⟩
    · exact int_sound _ opt
  | bool bv =>
    simp [conforms] at input; subst b
    cases op <;> simp [unaryType] at typed
    subst out; simp [unary,scalarOutcome,conforms]
  | text s =>
    simp [conforms] at input; subst b
    cases op <;> simp [unaryType] at typed
    all_goals first | subst out | obtain ⟨_,rfl⟩ := typed
    all_goals simp only [unary]
    · exact rfl
    · exact rfl
    · exact rfl
    · simp [scalarOutcome,conforms]; omega
    · exact rfl
    · split <;> simp [scalarOutcome,conforms]
    · split <;> simp [scalarOutcome,conforms]
    · exact parseIntCanon_sound s
    · exact parseDecimalCanon_sound s
    · exact parseFloatCanon_sound s
    · exact parseBoolCanon_sound s
    · exact parseDateCanon_sound s
    · exact parseTimestampCanon_sound s
  | bytes bs =>
    simp [conforms] at input; subst b
    cases op <;> simp [unaryType] at typed
  | date d =>
    simp [conforms] at input; obtain ⟨rfl,hlo,hhi⟩ := input
    cases op <;> simp [unaryType] at typed
    all_goals subst out
    all_goals simp only [unary]
    · split <;> simp_all [scalarOutcome,conforms]
    · have hc := calendar_parts_bound hlo hhi; simp [scalarOutcome,conforms]; omega
    · have hc := calendar_parts_bound hlo hhi; simp [scalarOutcome,conforms]; omega
    · have hc := calendar_parts_bound hlo hhi; simp [scalarOutcome,conforms]; omega
    · simp [scalarOutcome,conforms]; omega
  | timestamp ts =>
    simp [conforms] at input; obtain ⟨rfl,hlo,hhi⟩ := input
    have hd : -719162 ≤ ts / 86400000000 ∧ ts / 86400000000 ≤ 2932896 := by omega
    have hc := calendar_parts_bound hd.1 hd.2
    cases op <;> simp [unaryType] at typed
    all_goals subst out
    all_goals simp only [unary]
    · simp [scalarOutcome,conforms]; omega
    · simp [scalarOutcome,conforms]; omega
    · simp [scalarOutcome,conforms]; omega
    · simp [scalarOutcome,conforms]; omega
    · simp [scalarOutcome,conforms]; omega
    · simp [scalarOutcome,conforms]; exact hd
  | duration dur =>
    simp [conforms] at input; obtain ⟨rfl,_,_⟩ := input
    cases op <;> simp [unaryType] at typed
    subst out
    exact duration_sound (-dur) opt

theorem optional_lift {b a c v} (h : conforms ⟨b,a⟩ v) (lift : a = true → c = true) :
    conforms ⟨b,c⟩ v := by
  cases v <;> simp_all [conforms]

theorem binary_sound {op t u out x y} (typed : binaryType op t u = some out)
    (hx : conforms t x) (hy : conforms u y) :
    scalarOutcome out (binary op x y) := by
  obtain ⟨b,a⟩ := t
  obtain ⟨d,c⟩ := u
  cases op <;> cases b <;> cases d <;> simp [binaryType,numeric] at typed
  all_goals first
    | subst out
    | (obtain ⟨_,rfl⟩ := typed)
  all_goals
    cases x <;> simp [conforms] at hx
    all_goals cases y <;> simp [conforms] at hy
    all_goals simp only [binary,arithmetic,int_sound,decimal_sound,float_sound,date_sound,timestamp_sound,duration_sound]
    all_goals try split
    all_goals try simp only [int_sound,decimal_sound]
    all_goals first | exact Or.inl rfl | simp_all [scalarOutcome,conforms]

theorem ternary_sound {op t u v out x y z} (typed : ternaryType op t u v = some out)
    (hx : conforms t x) (hy : conforms u y) (hz : conforms v z) :
    scalarOutcome out (ternary op x y z) := by
  obtain ⟨b1,a1⟩ := t
  obtain ⟨b2,a2⟩ := u
  obtain ⟨b3,a3⟩ := v
  cases op <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [ternaryType] at typed
  all_goals subst out
  all_goals
    cases x <;> simp [conforms] at hx
    all_goals cases y <;> simp [conforms] at hy
    all_goals cases z <;> simp [conforms] at hz
    all_goals simp only [ternary]
    all_goals try split
    all_goals try split
    all_goals simp_all [scalarOutcome,conforms]

end DanaCore
