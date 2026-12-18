import DanaCore.NonInterference

namespace DanaCore

def exprChildren : Term → List Expr
  | .lit _ | .field _ => []
  | .if c a b | .ter _ c a b => [c,a,b]
  | .un _ x | .bucket x _ | .round x _ => [x]
  | .bin _ x y => [x,y]
  | .interpolate _ parts => parts.map Prod.fst

@[simp] theorem within_bottom (L : TagSet) : bottom.within L = true :=
  (confLevel L).keep_bot

@[simp] theorem label_within_join (L : TagSet) (a b : Label) :
    (a.join b).within L = (a.within L && b.within L) :=
  (confLevel L).keep_join a b

theorem eval_error_cases {fs r e code} (h : aligned fs r) (valid : validExpr fs e = true)
    (err : evalExpr ((fs.map Field.name).zip r) e = .error code) :
    code = .arithmetic ∨ code = .validation := by
  have safe := expression_sound fs ((fs.map Field.name).zip r) (aligned_bindings h) e valid
  rw [err] at safe
  exact safe

theorem foldl_join_keep (lv : Level) (es : List Expr) (f : Expr → Label) (init : Label) :
    lv.keep (es.foldl (fun a x => a.join (f x)) init) = true ↔
      lv.keep init = true ∧ ∀ x ∈ es, lv.keep (f x) = true := by
  rw [← List.foldl_map (f := f) (g := Label.join),lv.keep_fold]
  simp

theorem validExpr_parts {fs ty l f g term}
    (valid : validExpr fs (.e ty l f g term) = true) :
    termType fs term = some ty ∧
    annotations fs ty term (exprChildren term) = (l,f,g) ∧
    (match term with
     | .lit v => conforms v.ty v.payload
     | .field _ => True
     | .if c a b | .ter _ c a b => validExpr fs c = true ∧ validExpr fs a = true ∧ validExpr fs b = true
     | .un _ x | .bucket x _ | .round x _ => validExpr fs x = true
     | .bin _ x y => validExpr fs x = true ∧ validExpr fs y = true
     | .interpolate _ parts => ∀ p ∈ parts, validExpr fs p.1 = true) := by
  rw [validExpr.eq_def] at valid
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  refine ⟨valid.1.1,by cases term <;> exact valid.1.2,?_⟩
  cases term with
  | lit v => simpa using valid.2
  | field _ => trivial
  | «if» c a b | ter _ c a b => simpa [Bool.and_eq_true,and_assoc] using valid.2
  | un _ x | bucket x _ | round x _ => exact valid.2
  | bin _ x y => simpa [Bool.and_eq_true] using valid.2
  | interpolate _ parts =>
    intro p hp
    exact List.all_eq_true.mp valid.2 ⟨p,hp⟩ (List.mem_attach _ _)

theorem evalExpr_lit (row ty l f g v) :
    evalExpr row (.e ty l f g (.lit v)) = .ok ⟨ty,v.payload⟩ := by
  rw [evalExpr.eq_def]; rfl

theorem evalExpr_field (row ty l f g n) :
    evalExpr row (.e ty l f g (.field n)) =
      match row.lookup n with | some v => .ok ⟨ty,v.payload⟩ | none => .error .invalid := by
  rw [evalExpr.eq_def]
  cases h : row.lookup n <;> simp [h,Bind.bind,Except.bind,Pure.pure,Except.pure,throw,throwThe,MonadExceptOf.throw]

theorem evalExpr_if (row ty l f g c a b) :
    evalExpr row (.e ty l f g (.if c a b)) =
      match evalExpr row c with
      | .error e => .error e
      | .ok vc => match vc.payload with
        | .bool true => (evalExpr row a).map fun v => ⟨ty,v.payload⟩
        | .bool false => (evalExpr row b).map fun v => ⟨ty,v.payload⟩
        | _ => .error .invalid := by
  rw [evalExpr.eq_def]
  cases hc : evalExpr row c with
  | error e => simp [hc,Bind.bind,Except.bind]
  | ok vc =>
    simp only [hc,Bind.bind,Except.bind]
    cases vc.payload with
    | bool bv =>
      cases bv
      · cases evalExpr row b <;> simp [Pure.pure,Except.pure,Except.map]
      · cases evalExpr row a <;> simp [Pure.pure,Except.pure,Except.map]
    | _ => simp [throw,throwThe,MonadExceptOf.throw]

theorem evalExpr_un (row ty l f g op x) :
    evalExpr row (.e ty l f g (.un op x)) =
      match evalExpr row x with
      | .error e => .error e
      | .ok vx => (unary op vx.payload).map fun p => ⟨ty,p⟩ := by
  rw [evalExpr.eq_def]
  cases hx : evalExpr row x with
  | error e => simp [hx,Bind.bind,Except.bind]
  | ok vx =>
    simp only [hx,Bind.bind,Except.bind]
    cases unary op vx.payload <;> simp [Pure.pure,Except.pure,Except.map]

theorem evalExpr_bucket (row ty l f g x w) :
    evalExpr row (.e ty l f g (.bucket x w)) =
      match evalExpr row x with
      | .error e => .error e
      | .ok vx => match vx.payload with
        | .none => .ok ⟨ty,.none⟩
        | .int n => if w == 0 then .error .invalid else (intResult (n/w*w)).map fun p => ⟨ty,p⟩
        | _ => .error .invalid := by
  rw [evalExpr.eq_def]
  cases hx : evalExpr row x with
  | error e => simp [hx,Bind.bind,Except.bind]
  | ok vx =>
    simp only [hx,Bind.bind,Except.bind]
    cases vx.payload with
    | none => rfl
    | int n =>
      cases (w == 0)
      · simp only [Bool.false_eq_true,↓reduceIte]
        cases intResult (n/w*w) <;> simp [Pure.pure,Except.pure,Except.map]
      · simp [throw,throwThe,MonadExceptOf.throw]
    | _ => simp [throw,throwThe,MonadExceptOf.throw]

theorem evalExpr_round (row ty l f g x n) :
    evalExpr row (.e ty l f g (.round x n)) =
      match evalExpr row x with
      | .error e => .error e
      | .ok vx => match vx.payload with
        | .none => .ok ⟨ty,.none⟩
        | .decimal v => (decimalResult (roundEven v (10^(18-n)) * 10^(18-n))).map fun p => ⟨ty,p⟩
        | _ => .error .invalid := by
  rw [evalExpr.eq_def]
  cases hx : evalExpr row x with
  | error e => simp [hx,Bind.bind,Except.bind]
  | ok vx =>
    simp only [hx,Bind.bind,Except.bind]
    cases vx.payload with
    | none => rfl
    | decimal v =>
      cases decimalResult (roundEven v (10^(18-n)) * 10^(18-n)) <;>
        simp [Pure.pure,Except.pure,Except.map]
    | _ => simp [throw,throwThe,MonadExceptOf.throw]

theorem evalExpr_bin (row ty l f g op x y) :
    evalExpr row (.e ty l f g (.bin op x y)) =
      match evalExpr row x with
      | .error e => .error e
      | .ok vx =>
        if (op == .and && vx.payload == .bool false) || (op == .or && vx.payload == .bool true) ||
            (op == .default && vx.payload != .none) then .ok ⟨ty,vx.payload⟩
        else match evalExpr row y with
          | .error e => .error e
          | .ok vy => (binary op vx.payload vy.payload).map fun p => ⟨ty,p⟩ := by
  rw [evalExpr.eq_def]
  cases hx : evalExpr row x with
  | error e => simp [hx,Bind.bind,Except.bind]
  | ok vx =>
    simp only [hx,Bind.bind,Except.bind]
    by_cases hs : ((op == .and && vx.payload == .bool false) || (op == .or && vx.payload == .bool true) ||
        (op == .default && vx.payload != .none)) = true
    · simp [hs,Pure.pure,Except.pure]
    · simp only [hs,Bool.false_eq_true,↓reduceIte]
      cases evalExpr row y with
      | error e => simp
      | ok vy =>
        cases binary op vx.payload vy.payload <;> simp [Pure.pure,Except.pure,Except.map]

theorem evalExpr_ter (row ty l f g op a b c) :
    evalExpr row (.e ty l f g (.ter op a b c)) =
      match evalExpr row a with
      | .error e => .error e
      | .ok va => match evalExpr row b with
        | .error e => .error e
        | .ok vb => match evalExpr row c with
          | .error e => .error e
          | .ok vc => (ternary op va.payload vb.payload vc.payload).map fun p => ⟨ty,p⟩ := by
  rw [evalExpr.eq_def]
  cases ha : evalExpr row a with
  | error e => simp [ha,Bind.bind,Except.bind]
  | ok va =>
    simp only [ha,Bind.bind,Except.bind]
    cases evalExpr row b with
    | error e => simp
    | ok vb =>
      cases evalExpr row c with
      | error e => simp
      | ok vc =>
        cases ternary op va.payload vb.payload vc.payload <;> simp [Pure.pure,Except.pure,Except.map]

theorem evalExpr_interpolate (row ty l f g s parts) :
    evalExpr row (.e ty l f g (.interpolate s parts)) =
      (parts.attach.mapM fun pair => (evalExpr row pair.val.1).map fun v => display v.payload ++ pair.val.2).map
        fun pieces => ⟨ty,.text (s ++ String.join pieces)⟩ := by
  rw [evalExpr.eq_def]
  have hfn : (fun pair : {p // p ∈ parts} => do return display (← evalExpr row pair.val.1).payload ++ pair.val.2) =
      (fun pair : {p // p ∈ parts} => (evalExpr row pair.val.1).map fun v => display v.payload ++ pair.val.2) := by
    funext pair; cases evalExpr row pair.val.1 <;> rfl
  dsimp only
  rw [hfn]
  cases parts.attach.mapM (fun pair => (evalExpr row pair.val.1).map fun v => display v.payload ++ pair.val.2) <;> rfl

private theorem float_neg_ok {b : UInt64} (fin : b.toNat / 2^52 % 2048 < 2047) :
    ∃ out, floatResult (-(floatUnits b)) 1 = .ok (.float out) := by
  unfold floatResult
  simp only [Int.natAbs_neg,Int.natAbs_one,Nat.div_one,Int.one_mul]
  have hn : (floatUnits b).natAbs =
      if b.toNat / 2^52 % 2048 == 0 then b.toNat % 2^52
      else (2^52 + b.toNat % 2^52) * 2^(b.toNat / 2^52 % 2048 - 1) := by
    unfold floatUnits
    dsimp only
    split <;> simp
  have hshift_bits : ((floatUnits b).natAbs.log2 - 52) * 2^52 +
      (roundEven (-(floatUnits b)) (2 ^ ((floatUnits b).natAbs.log2 - 52))).natAbs < 2047 * 2^52 := by
    have hre : ∀ (k n : Nat),
        (roundEven (-(Int.ofNat n)) (Int.ofNat (2^k))).natAbs =
          if 2 * (n % 2^k) > 2^k || (2 * (n % 2^k) == 2^k && (n / 2^k) % 2 == 1) then n / 2^k + 1 else n / 2^k := by
      intro k n
      unfold roundEven
      have hpos : (Int.ofNat (2^k)).natAbs = 2^k := rfl
      have hneg : (-(Int.ofNat n)).natAbs = n := by simp
      rw [hpos,hneg]
      split <;> simp
    have hpow : (2 : Int) ^ ((floatUnits b).natAbs.log2 - 52) = Int.ofNat (2 ^ ((floatUnits b).natAbs.log2 - 52)) := rfl
    have heq : (roundEven (-(floatUnits b)) (2 ^ ((floatUnits b).natAbs.log2 - 52))).natAbs =
        (roundEven (-(Int.ofNat (floatUnits b).natAbs)) (Int.ofNat (2 ^ ((floatUnits b).natAbs.log2 - 52)))).natAbs := by
      unfold roundEven
      have h1 : (-(floatUnits b)).natAbs = (floatUnits b).natAbs := by simp
      have h2 : (-(Int.ofNat (floatUnits b).natAbs)).natAbs = (floatUnits b).natAbs := by simp
      rw [h1,h2,hpow]
      split <;> split <;> simp
    rw [heq,hre,hn]
    have hm : b.toNat % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
    cases he0 : (b.toNat / 2^52 % 2048 == 0) with
    | true =>
      simp only [↓reduceIte]
      have hlog : (b.toNat % 2^52).log2 < 52 := by
        by_cases mz : b.toNat % 2^52 = 0
        · simp [mz]
        · exact (Nat.log2_lt mz).mpr hm
      have hz : (b.toNat % 2^52).log2 - 52 = 0 := by omega
      rw [hz]; simp [Nat.mod_one]; omega
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      have he1 : 1 ≤ b.toNat / 2^52 % 2048 := by
        have : b.toNat / 2^52 % 2048 ≠ 0 := by simpa using he0
        omega
      have hge : 2 ^ (52 + (b.toNat / 2^52 % 2048 - 1)) ≤ (2^52 + b.toNat % 2^52) * 2^(b.toNat / 2^52 % 2048 - 1) := by
        rw [Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have hlt : (2^52 + b.toNat % 2^52) * 2^(b.toNat / 2^52 % 2048 - 1) < 2 ^ (53 + (b.toNat / 2^52 % 2048 - 1)) := by
        rw [show 53 + (b.toNat / 2^52 % 2048 - 1) = (52 + 1) + (b.toNat / 2^52 % 2048 - 1) by omega,
          Nat.pow_add,Nat.pow_succ]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      have hnz : (2^52 + b.toNat % 2^52) * 2^(b.toNat / 2^52 % 2048 - 1) ≠ 0 := by
        have := Nat.two_pow_pos (52 + (b.toNat / 2^52 % 2048 - 1))
        omega
      have hlog : ((2^52 + b.toNat % 2^52) * 2^(b.toNat / 2^52 % 2048 - 1)).log2 = 52 + (b.toNat / 2^52 % 2048 - 1) := by
        have lo := (Nat.le_log2 hnz).mpr hge
        have hi := (Nat.log2_lt hnz).mpr hlt
        omega
      have hsub : ((2^52 + b.toNat % 2^52) * 2^(b.toNat / 2^52 % 2048 - 1)).log2 - 52 = b.toNat / 2^52 % 2048 - 1 := by
        omega
      rw [hsub]
      have hpowpos : 0 < 2^(b.toNat / 2^52 % 2048 - 1) := Nat.two_pow_pos _
      rw [Nat.mul_mod_left,Nat.mul_div_cancel _ hpowpos]
      have hp0 : ¬(0 > 2^(b.toNat / 2^52 % 2048 - 1)) := by omega
      have hne0 : (0 == 2^(b.toNat / 2^52 % 2048 - 1)) = false := by
        rw [beq_eq_false_iff_ne]; omega
      simp [hp0,hne0]
      have hmul : (b.toNat / 2^52 % 2048 - 1) * 2^52 + 2^52 = (b.toNat / 2^52 % 2048) * 2^52 := by
        rw [← Nat.add_one_mul]; congr 1; omega
      have hle : (b.toNat / 2^52 % 2048) * 2^52 ≤ 2046 * 2^52 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  have hnotge : ¬(((floatUnits b).natAbs.log2 - 52) * 2^52 +
      (roundEven (-(floatUnits b)) (2 ^ ((floatUnits b).natAbs.log2 - 52))).natAbs ≥ 2047 * 2^52) := by
    omega
  simp [hnotge]

private theorem calendarYear_bound (day : Int) (k lo hi : Nat)
    (h1 : 1 ≤ lo) (hlo : lo ≤ hi) (hle : yearStart lo ≤ day) :
    1 ≤ calendarYear day k lo hi ∧ yearStart (calendarYear day k lo hi) ≤ day := by
  induction k generalizing lo hi with
  | zero => exact ⟨h1,hle⟩
  | succ k ih =>
    unfold calendarYear
    dsimp only
    split
    · rename_i hmid
      exact ih ((lo + hi) / 2) hi (by omega) (by omega) hmid
    · exact ih lo ((lo + hi) / 2) h1 (by omega) hle

private theorem calendarMonth_bound (ls : List Nat) (m d : Nat) (hpos : 1 ≤ d) :
    1 ≤ (calendarMonth ls m d).2 ∧ (calendarMonth ls m d).2 ≤ d := by
  induction ls generalizing m d with
  | nil => exact ⟨hpos,Nat.le_refl _⟩
  | cons len rest ih =>
    unfold calendarMonth
    split
    · exact ⟨hpos,Nat.le_refl _⟩
    · rename_i hgt
      have hnext : 1 ≤ d - len := by omega
      obtain ⟨a,b⟩ := ih (m + 1) (d - len) hnext
      exact ⟨a,by omega⟩

private theorem coarsen_ok {d : Int} (lo : -719162 ≤ d) (hi : d ≤ 2932896) :
    -719162 ≤ d - (calendar d).2.2 + 1 ∧ d - (calendar d).2.2 + 1 ≤ 2932896 := by
  unfold calendar
  dsimp only
  have h1 : yearStart 1 = -719162 := by decide
  obtain ⟨hy1,hyle⟩ := calendarYear_bound d 14 1 10000 (by omega) (by omega) (by rw [h1]; exact lo)
  have hdpos : 1 ≤ (d - yearStart (calendarYear d 14 1 10000) + 1).toNat := by omega
  obtain ⟨hm1,hm2⟩ := calendarMonth_bound
    [31,(yearStart (calendarYear d 14 1 10000 + 1) - yearStart (calendarYear d 14 1 10000) - 337).toNat,31,30,31,30,31,31,30,31,30]
    1 (d - yearStart (calendarYear d 14 1 10000) + 1).toNat hdpos
  have hys1 : -719162 ≤ yearStart (calendarYear d 14 1 10000) := by
    unfold yearStart; dsimp only
    have : 0 ≤ Int.ofNat (365 * (calendarYear d 14 1 10000 - 1) + (calendarYear d 14 1 10000 - 1) / 4 -
        (calendarYear d 14 1 10000 - 1) / 100 + (calendarYear d 14 1 10000 - 1) / 400) := Int.natCast_nonneg _
    omega
  omega

private theorem floatResult_small_ok {a b : Int} (hb : 0 < b.natAbs)
    (hbound : a.natAbs / b.natAbs < 2^2000) :
    ∃ out, floatResult a b = .ok (.float out) := by
  unfold floatResult
  have hbnz : (b == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hb
  simp only [hbnz,Bool.false_eq_true,↓reduceIte]
  let q0 := a.natAbs / b.natAbs
  let shift := q0.log2 - 52
  have hshift_lt : shift < 1948 := by
    by_cases hq0 : q0 = 0
    · simp [shift,hq0]
    · have hlog : q0.log2 < 2000 := (Nat.log2_lt hq0).mpr hbound
      omega
  have hq0_lt : q0 < 2 ^ (shift + 53) := by
    by_cases hq0 : q0 = 0
    · rw [hq0]; exact Nat.two_pow_pos _
    · have h1 : q0 < 2 ^ (q0.log2 + 1) := (Nat.log2_lt hq0).mp (Nat.lt_succ_self _)
      have h2 : q0.log2 + 1 ≤ shift + 53 := by omega
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) h2)
  have hdiv_lt : a.natAbs / (b.natAbs * 2 ^ shift) < 2 ^ 53 := by
    rw [← Nat.div_div_eq_div_mul]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos shift)]
    rw [Nat.pow_add,Nat.mul_comm] at hq0_lt
    exact hq0_lt
  have hm_le : (roundEven a (b * 2 ^ shift)).natAbs ≤ 2 ^ 53 := by
    unfold roundEven
    have hd : (b * (2 : Int) ^ shift).natAbs = b.natAbs * 2 ^ shift := by
      rw [Int.natAbs_mul,Int.natAbs_pow]; rfl
    rw [hd]
    split <;> (simp; split <;> omega)
  have hbits : shift * 2 ^ 52 + (roundEven a (b * 2 ^ shift)).natAbs < 2047 * 2 ^ 52 := by
    have h1 : shift * 2 ^ 52 ≤ 1947 * 2 ^ 52 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hnotge : ¬(shift * 2 ^ 52 + (roundEven a (b * 2 ^ shift)).natAbs ≥ 2047 * 2 ^ 52) := by omega
  split
  · rename_i hge; exact absurd hge hnotge
  · exact ⟨_,rfl⟩

private theorem float_toFloat_int_ok {n : Int} (hlo : -(2^63) ≤ n) (hhi : n < 2^63) :
    ∃ out, floatResult (n * 2^1074) 1 = .ok (.float out) := by
  apply floatResult_small_ok (by decide)
  rw [Int.natAbs_mul,Int.natAbs_one,Nat.div_one,Int.natAbs_pow]
  have h2 : (2 : Int).natAbs = 2 := rfl
  rw [h2]
  have hna : n.natAbs ≤ 2 ^ 63 := by omega
  have h1 : n.natAbs * 2 ^ 1074 ≤ 2 ^ 63 * 2 ^ 1074 := Nat.mul_le_mul_right _ hna
  rw [← Nat.pow_add] at h1
  exact Nat.lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) (by decide))

private theorem float_toFloat_dec_ok {n : Int} (hb : n.natAbs < 2^127) :
    ∃ out, floatResult (n * 2^1074) scale = .ok (.float out) := by
  apply floatResult_small_ok (by decide)
  rw [Int.natAbs_mul,Int.natAbs_pow]
  have h2 : (2 : Int).natAbs = 2 := rfl
  rw [h2]
  have hdiv : n.natAbs * 2 ^ 1074 / scale.natAbs ≤ n.natAbs * 2 ^ 1074 := Nat.div_le_self _ _
  have hmul : n.natAbs * 2 ^ 1074 < 2 ^ 127 * 2 ^ 1074 := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at hmul
  exact Nat.lt_trans (Nat.lt_of_le_of_lt hdiv hmul) (Nat.pow_lt_pow_right (by decide) (by decide))

theorem unary_non_arith_ok {op : Unary} {t out : ScalarTy} {p : Payload}
    (ht : unaryType op t = some out) (hc : conforms t p)
    (notArith : unaryArithFallible op t.base = false) (notVal : isValidation op = false) :
    ∃ q, unary op p = .ok q := by
  cases p with
  | none => exact ⟨.none,by cases op <;> rfl⟩
  | int n =>
    cases op <;> cases hb : t.base <;> simp [unaryType,unaryArithFallible,isValidation,hb] at ht notArith notVal
    all_goals simp [conforms,hb] at hc
    all_goals simp only [unary]
    · exact ⟨_,rfl⟩
    · obtain ⟨w,hw⟩ := float_toFloat_int_ok hc.1 hc.2; exact ⟨.float w,hw⟩
  | decimal n =>
    cases op <;> cases hb : t.base <;> simp [unaryType,unaryArithFallible,isValidation,hb] at ht notArith notVal
    all_goals simp [conforms,hb] at hc
    all_goals simp only [unary]
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨w,hw⟩ := float_toFloat_dec_ok hc; exact ⟨.float w,hw⟩
  | float b =>
    cases op <;> cases hb : t.base <;> simp [unaryType,unaryArithFallible,isValidation,hb] at ht notArith notVal
    all_goals simp [conforms,hb] at hc
    all_goals simp only [unary]
    · obtain ⟨w,hw⟩ := float_neg_ok hc.1; exact ⟨.float w,hw⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  | date d =>
    cases op <;> cases hb : t.base <;> simp [unaryType,unaryArithFallible,isValidation,hb] at ht notArith notVal
    all_goals simp [conforms,hb] at hc
    all_goals simp only [unary]
    · obtain ⟨c1,c2⟩ := coarsen_ok hc.1 hc.2; simp [c1,c2]
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  | _ =>
    cases op <;> cases hb : t.base <;> simp [unaryType,unaryArithFallible,isValidation,hb] at ht notArith notVal
    all_goals simp [conforms,hb] at hc
    all_goals simp only [unary]
    all_goals exact ⟨_,rfl⟩

theorem binary_non_arith_ok {op : Binary} {a b out : ScalarTy} {p q : Payload}
    (ht : binaryType op a b = some out) (hp : conforms a p) (hq : conforms b q)
    (notArith : binaryArithFallible op = false) :
    ∃ r, binary op p q = .ok r := by
  cases op <;> simp [binaryArithFallible] at notArith
  all_goals
    cases ha : a.base <;> cases hb : b.base <;> simp [binaryType,ha,hb] at ht
    all_goals cases p <;> cases q <;> simp [conforms,ha,hb] at hp hq <;> simp [binary]

theorem ternary_ok {op : Ternary} {a b c out : ScalarTy} {pa pb pc : Payload}
    (ht : ternaryType op a b c = some out)
    (ha : conforms a pa) (hb : conforms b pb) (hc : conforms c pc) :
    ∃ r, ternary op pa pb pc = .ok r := by
  cases op <;> cases hba : a.base <;> cases hbb : b.base <;> cases hbc : c.base <;>
    simp [ternaryType,hba,hbb,hbc] at ht
  all_goals
    cases pa <;> cases pb <;> cases pc <;> simp [conforms,hba,hbb,hbc] at ha hb hc
    all_goals simp [ternary]
    all_goals split <;> try exact ⟨_,rfl⟩
    all_goals split <;> exact ⟨_,rfl⟩

theorem no_arith_when_false {fs r e} (h : aligned fs r) (valid : validExpr fs e = true)
    (noArith : (exprUnvalidatedFail e).1 = false) :
    evalExpr ((fs.map Field.name).zip r) e ≠ .error .arithmetic := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨hty,_,hsub⟩ := validExpr_parts valid
    intro err
    cases term with
    | lit v => rw [evalExpr_lit] at err; cases err
    | field n =>
      rw [evalExpr_field] at err
      cases hl : ((fs.map Field.name).zip r).lookup n <;> simp [hl] at err
    | «if» c a b =>
      rw [exprUnvalidatedFail.eq_def] at noArith
      simp [Bool.or_eq_false_iff] at noArith
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      rw [evalExpr_if] at err
      cases ec : evalExpr ((fs.map Field.name).zip r) c with
      | error code =>
        simp only [ec] at err; cases err
        exact ih c hc hsub.1 noArith.1 ec
      | ok vc =>
        have sc := safe_value (expression_sound _ _ (aligned_bindings h) c hsub.1) ec
        simp [termType] at hty
        simp only [ec] at err
        cases vp : vc.payload with
        | bool bval =>
          simp only [vp] at err
          cases bval
          · cases eb : evalExpr ((fs.map Field.name).zip r) b with
            | error code => simp only [eb] at err; cases err; exact ih b hb hsub.2.2 noArith.2.2 eb
            | ok _ => simp only [eb] at err; cases err
          · cases ea : evalExpr ((fs.map Field.name).zip r) a with
            | error code => simp only [ea] at err; cases err; exact ih a ha hsub.2.1 noArith.2.1 ea
            | ok _ => simp only [ea] at err; cases err
        | _ => have := sc.2; rw [hty.1.1,vp] at this; simp [conforms] at this
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      rw [exprUnvalidatedFail.eq_def] at noArith
      have hna : unaryArithFallible op x.ty.base = false := by
        cases huf : unaryArithFallible op x.ty.base <;> simp [huf] at noArith ⊢
      have nx : (exprUnvalidatedFail x).1 = false := by
        simpa [hna] using noArith
      rw [evalExpr_un] at err
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code =>
        simp only [ex] at err; cases err
        exact ih x hx hsub nx ex
      | ok vx =>
        have sx := safe_value (expression_sound _ _ (aligned_bindings h) x hsub) ex
        simp only [ex] at err
        cases eu : unary op vx.payload with
        | ok _ => simp only [eu] at err; cases err
        | error code =>
          simp only [eu] at err; cases err
          by_cases hv : isValidation op = true
          · cases op <;> simp [isValidation] at hv
            all_goals cases vp : vx.payload <;> rw [vp] at eu <;> simp [unary] at eu
            all_goals split at eu <;> cases eu
          · obtain ⟨_,hok⟩ := unary_non_arith_ok hty sx.2 hna (Bool.eq_false_iff.mpr hv)
            rw [hok] at eu; cases eu
    | bucket x w => rw [exprUnvalidatedFail.eq_def] at noArith; simp at noArith
    | round x n => rw [exprUnvalidatedFail.eq_def] at noArith; simp at noArith
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      rw [exprUnvalidatedFail.eq_def] at noArith
      have notArithOp : binaryArithFallible op = false := by
        cases hba : binaryArithFallible op <;> simp [hba] at noArith ⊢
      have nxy : (exprUnvalidatedFail x).1 = false ∧ (exprUnvalidatedFail y).1 = false := by
        simp only [notArithOp,Bool.false_eq_true,↓reduceIte] at noArith
        split at noArith <;> simpa [Bool.or_eq_false_iff] using noArith
      rw [evalExpr_bin] at err
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code => simp only [ex] at err; cases err; exact ih x hx hsub.1 nxy.1 ex
      | ok vx =>
        simp only [ex] at err
        split at err
        · cases err
        · cases ey : evalExpr ((fs.map Field.name).zip r) y with
          | error code => simp only [ey] at err; cases err; exact ih y hy hsub.2 nxy.2 ey
          | ok vy =>
            simp only [ey] at err
            have sx := safe_value (expression_sound _ _ (aligned_bindings h) x hsub.1) ex
            have sy := safe_value (expression_sound _ _ (aligned_bindings h) y hsub.2) ey
            obtain ⟨_,hok⟩ := binary_non_arith_ok hty sx.2 sy.2 notArithOp
            rw [hok] at err; cases err
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      rw [exprUnvalidatedFail.eq_def] at noArith
      simp [Bool.or_eq_false_iff] at noArith
      rw [evalExpr_ter] at err
      cases ea : evalExpr ((fs.map Field.name).zip r) a with
      | error code => simp only [ea] at err; cases err; exact ih a ha hsub.1 noArith.1.1 ea
      | ok va =>
        simp only [ea] at err
        cases eb : evalExpr ((fs.map Field.name).zip r) b with
        | error code => simp only [eb] at err; cases err; exact ih b hb hsub.2.1 noArith.1.2 eb
        | ok vb =>
          simp only [eb] at err
          cases ec : evalExpr ((fs.map Field.name).zip r) c with
          | error code => simp only [ec] at err; cases err; exact ih c hc hsub.2.2 noArith.2 ec
          | ok vc =>
            simp only [ec] at err
            have sa := safe_value (expression_sound _ _ (aligned_bindings h) a hsub.1) ea
            have sb := safe_value (expression_sound _ _ (aligned_bindings h) b hsub.2.1) eb
            have sc := safe_value (expression_sound _ _ (aligned_bindings h) c hsub.2.2) ec
            obtain ⟨_,hok⟩ := ternary_ok hty sa.2 sb.2 sc.2
            rw [hok] at err; cases err
    | interpolate s parts =>
      rw [exprUnvalidatedFail.eq_def] at noArith
      have allParts : ∀ p ∈ parts, (exprUnvalidatedFail p.1).1 = false := by
        have fold_false : ∀ (ps : List {p // p ∈ parts}) (init : Bool × Trust),
            (ps.foldl (fun (accC,accT) pair =>
              let (c,tr) := exprUnvalidatedFail pair.val.1
              (accC || c,maxTrust accT tr)) init).1 = false →
            init.1 = false ∧ ∀ pair ∈ ps, (exprUnvalidatedFail pair.val.1).1 = false := by
          intro ps
          induction ps with
          | nil => intro init h; exact ⟨h,by simp⟩
          | cons hd tl ihp =>
            intro init h
            rw [List.foldl_cons] at h
            obtain ⟨h1,h2⟩ := ihp _ h
            simp [Bool.or_eq_false_iff] at h1
            refine ⟨h1.1,?_⟩
            intro pair mem
            rcases List.mem_cons.mp mem with rfl|ht
            · exact h1.2
            · exact h2 pair ht
        intro p hp
        exact (fold_false parts.attach (false,.trusted) noArith).2 ⟨p,hp⟩ (List.mem_attach _ _)
      rw [evalExpr_interpolate] at err
      cases hm : parts.attach.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r) pair.val.1).map fun v => display v.payload ++ pair.val.2) with
      | ok _ => simp only [hm] at err; cases err
      | error code =>
        simp only [hm] at err; cases err
        obtain ⟨pair,_,herr⟩ := map_error hm
        have hlt : sizeOf pair.val.1 < sizeOf (Expr.e ty l f g (.interpolate s parts)) := by
          have := List.sizeOf_lt_of_mem pair.property
          cases pair with | mk p _ => cases p; simp at this ⊢; omega
        cases ep : evalExpr ((fs.map Field.name).zip r) pair.val.1 with
        | ok _ => simp only [ep] at herr; cases herr
        | error code =>
          simp only [ep] at herr; cases herr
          exact ih pair.val.1 hlt (hsub pair.val pair.property) (allParts pair.val pair.property) ep

end DanaCore
