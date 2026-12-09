import DanaCore.ExprEval

namespace DanaCore

@[simp] theorem maxTrust_trusted_iff {a b : Trust} :
    maxTrust a b = .trusted ↔ a = .trusted ∧ b = .trusted := by
  cases a <;> cases b <;> decide

@[simp] theorem trust_bottom : bottom.trust = .trusted := rfl

@[simp] theorem trust_join (a b : Label) :
    (a.join b).trust = maxTrust a.trust b.trust := by
  cases a with | mk _ ta => cases b with | mk _ tb => cases ta <;> cases tb <;> rfl

def interpFold (path : List Nat) (row : List (String × Value))
    (items : List ((Expr × String) × Nat)) (init : Bool × ExprValEvents) :
    Bool × ExprValEvents :=
  items.foldl (fun acc item =>
    if acc.1 then acc else
    let head := exprValidations (path ++ [item.2]) row item.1.1
    match evalExpr row item.1.1 with
    | .error _ => (true,acc.2 ++ head)
    | .ok _ => (false,acc.2 ++ head)) init

theorem interpFold_true (path row items xs) :
    interpFold path row items (true,xs) = (true,xs) := by
  induction items with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem interpFold_append (path row items xs) :
    (interpFold path row items (false,xs)).2 = xs ++ (interpFold path row items (false,[])).2 := by
  induction items generalizing xs with
  | nil => simp [interpFold]
  | cons hd tl ih =>
    simp only [interpFold,List.foldl_cons,Bool.false_eq_true,↓reduceIte,List.nil_append]
    cases evalExpr row hd.1.1 with
    | error _ =>
      change (interpFold path row tl (true,xs ++ exprValidations (path ++ [hd.2]) row hd.1.1)).2 =
        xs ++ (interpFold path row tl (true,exprValidations (path ++ [hd.2]) row hd.1.1)).2
      rw [interpFold_true,interpFold_true]
    | ok _ =>
      change (interpFold path row tl (false,xs ++ exprValidations (path ++ [hd.2]) row hd.1.1)).2 =
        xs ++ (interpFold path row tl (false,exprValidations (path ++ [hd.2]) row hd.1.1)).2
      rw [ih (xs ++ _),ih (exprValidations _ _ _),List.append_assoc]

theorem interpFold_cons_err (path row hd tl code) (h : evalExpr row hd.1.1 = .error code) :
    (interpFold path row (hd :: tl) (false,[])).2 = exprValidations (path ++ [hd.2]) row hd.1.1 := by
  simp only [interpFold,List.foldl_cons,Bool.false_eq_true,↓reduceIte,h,List.nil_append]
  change (interpFold path row tl (true,exprValidations (path ++ [hd.2]) row hd.1.1)).2 = _
  rw [interpFold_true]

theorem interpFold_cons_ok (path row hd tl v) (h : evalExpr row hd.1.1 = .ok v) :
    (interpFold path row (hd :: tl) (false,[])).2 =
      exprValidations (path ++ [hd.2]) row hd.1.1 ++ (interpFold path row tl (false,[])).2 := by
  simp only [interpFold,List.foldl_cons,Bool.false_eq_true,↓reduceIte,h,List.nil_append]
  exact interpFold_append path row tl _

theorem interpFold_mem_idx (path row items) :
    ∀ pair ∈ (interpFold path row items (false,[])).2, ∃ item ∈ items, path ++ [item.2] <+: pair.1 := by
  induction items with
  | nil => intro pair mem; simp [interpFold] at mem
  | cons hd tl ih =>
    intro pair mem
    cases he : evalExpr row hd.1.1 with
    | error c =>
      rw [interpFold_cons_err path row hd tl c he] at mem
      exact ⟨hd,List.mem_cons_self,exprValidations_prefix _ _ _ pair mem⟩
    | ok v =>
      rw [interpFold_cons_ok path row hd tl v he] at mem
      rcases List.mem_append.mp mem with h1|h2
      · exact ⟨hd,List.mem_cons_self,exprValidations_prefix _ _ _ pair h1⟩
      · obtain ⟨it,hit,hp⟩ := ih pair h2
        exact ⟨it,List.mem_cons_of_mem _ hit,hp⟩

theorem exprValidations_interp (path row ty l f g s parts) :
    exprValidations path row (.e ty l f g (.interpolate s parts)) =
      (interpFold path row parts.zipIdx (false,[])).2 := by
  rw [exprValidations]
  dsimp only [interpFold]
  have aux : ∀ (l : List ((Expr × String) × Nat)) (init : Bool × ExprValEvents),
      l.attach.foldl (fun (acc : Bool × ExprValEvents) item =>
        if acc.1 then acc else
        let x := item.val.1.1
        let idx := item.val.2
        let head := exprValidations (path ++ [idx]) row x
        match evalExpr row x with
        | .error _ => (true,acc.2 ++ head)
        | .ok _ => (false,acc.2 ++ head)) init =
      l.foldl (fun (acc : Bool × ExprValEvents) item =>
        if acc.1 then acc else
        let head := exprValidations (path ++ [item.2]) row item.1.1
        match evalExpr row item.1.1 with
        | .error _ => (true,acc.2 ++ head)
        | .ok _ => (false,acc.2 ++ head)) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons hd tl ih =>
      intro init
      rw [List.attach_cons,List.foldl_cons,List.foldl_cons,List.foldl_map]
      exact ih _
  exact congrArg Prod.snd (aux parts.zipIdx (false,[]))

private theorem zipIdx_ge (xs : List α) (m : Nat) :
    ∀ p ∈ xs.zipIdx m, m ≤ p.2 := by
  induction xs generalizing m with
  | nil => intro p hp; cases hp
  | cons _ tl ih =>
    intro p hp
    simp only [List.zipIdx_cons,List.mem_cons] at hp
    rcases hp with rfl|ht
    · exact Nat.le_refl _
    · have := ih (m + 1) p ht; omega

theorem filter_interpFold_tail (path row k) (xs : List (Expr × String)) :
    ((interpFold path row (xs.zipIdx (k + 1)) (false,[])).2).filter
      (fun pair => (path ++ [k]).isPrefixOf pair.1) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro pair mem
  obtain ⟨it,hit,hp⟩ := interpFold_mem_idx path row _ pair mem
  have hge := zipIdx_ge xs (k + 1) it hit
  have hne : k ≠ it.2 := by omega
  simp [List.isPrefixOf_iff_prefix,prefix_disjoint hne hp]

theorem filter_interpFold_head (path row k) (xs : List (Expr × String)) (hd : Expr × String) :
    ((interpFold path row ((hd,k) :: xs.zipIdx (k + 1)) (false,[])).2).filter
      (fun pair => (path ++ [k]).isPrefixOf pair.1) = exprValidations (path ++ [k]) row hd.1 := by
  cases he : evalExpr row hd.1 with
  | error c =>
    rw [interpFold_cons_err path row (hd,k) _ c he]
    exact filter_prefix_self (exprValidations_prefix _ _ _)
  | ok v =>
    rw [interpFold_cons_ok path row (hd,k) _ v he,List.filter_append]
    rw [filter_prefix_self (exprValidations_prefix _ _ _),filter_interpFold_tail path row k xs,List.append_nil]

theorem mapM_interp_attach (row : List (String × Value)) (parts : List (Expr × String)) :
    parts.attach.mapM (fun pair => (evalExpr row pair.val.1).map fun v => display v.payload ++ pair.val.2) =
      parts.mapM (fun pair => (evalExpr row pair.1).map fun v => display v.payload ++ pair.2) := by
  induction parts with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.attach_cons,List.mapM_cons,List.mapM_cons,List.mapM_map]
    exact congrArg (fun m => (evalExpr row hd.1).map (fun v => display v.payload ++ hd.2) >>= fun a => m >>= fun b => pure (a :: b)) ih

theorem exprVal_if_cond {path r₁ r₂ ty l f g c a b}
    (veq : exprValidations path r₁ (.e ty l f g (.if c a b)) =
      exprValidations path r₂ (.e ty l f g (.if c a b))) :
    exprValidations (path ++ [0]) r₁ c = exprValidations (path ++ [0]) r₂ c := by
  have filt : ∀ r, (exprValidations path r (.e ty l f g (.if c a b))).filter
      (fun pair => (path ++ [0]).isPrefixOf pair.1) = exprValidations (path ++ [0]) r c := by
    intro r
    rw [exprValidations]
    cases evalExpr r c with
    | error _ => exact filter_prefix_self (exprValidations_prefix _ _ _)
    | ok vc => cases vc with | mk _ vp => cases vp with
      | bool bv => cases bv <;>
        rw [List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _),
          filter_prefix_empty (by decide) (exprValidations_prefix _ _ _),List.append_nil]
      | _ => exact filter_prefix_self (exprValidations_prefix _ _ _)
  rw [← filt r₁,← filt r₂,veq]

theorem exprVal_if_true {path r₁ r₂ ty l f g c a b vty₁ vty₂}
    (veq : exprValidations path r₁ (.e ty l f g (.if c a b)) =
      exprValidations path r₂ (.e ty l f g (.if c a b)))
    (ec₁ : evalExpr r₁ c = .ok ⟨vty₁,.bool true⟩)
    (ec₂ : evalExpr r₂ c = .ok ⟨vty₂,.bool true⟩) :
    exprValidations (path ++ [1]) r₁ a = exprValidations (path ++ [1]) r₂ a := by
  have hf := congrArg (List.filter fun pair => (path ++ [1]).isPrefixOf pair.1) veq
  rw [exprValidations,exprValidations,ec₁,ec₂] at hf
  dsimp only at hf
  rw [List.filter_append,List.filter_append,
    filter_prefix_empty (by decide : 1 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_empty (by decide : 1 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _)] at hf
  simpa using hf

theorem exprVal_if_false {path r₁ r₂ ty l f g c a b vty₁ vty₂}
    (veq : exprValidations path r₁ (.e ty l f g (.if c a b)) =
      exprValidations path r₂ (.e ty l f g (.if c a b)))
    (ec₁ : evalExpr r₁ c = .ok ⟨vty₁,.bool false⟩)
    (ec₂ : evalExpr r₂ c = .ok ⟨vty₂,.bool false⟩) :
    exprValidations (path ++ [2]) r₁ b = exprValidations (path ++ [2]) r₂ b := by
  have hf := congrArg (List.filter fun pair => (path ++ [2]).isPrefixOf pair.1) veq
  rw [exprValidations,exprValidations,ec₁,ec₂] at hf
  dsimp only at hf
  rw [List.filter_append,List.filter_append,
    filter_prefix_empty (by decide : 2 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_empty (by decide : 2 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _)] at hf
  simpa using hf

theorem exprVal_un_arg {path r₁ r₂ ty l f g op x}
    (veq : exprValidations path r₁ (.e ty l f g (.un op x)) =
      exprValidations path r₂ (.e ty l f g (.un op x))) :
    exprValidations (path ++ [0]) r₁ x = exprValidations (path ++ [0]) r₂ x := by
  have filt : ∀ r, (exprValidations path r (.e ty l f g (.un op x))).filter
      (fun pair => (path ++ [0]).isPrefixOf pair.1) = exprValidations (path ++ [0]) r x := by
    intro r
    have hnot : (path ++ [0]).isPrefixOf path = false := by
      rw [Bool.eq_false_iff]; intro hp
      have := (List.isPrefixOf_iff_prefix.mp hp).length_le; simp at this
      omega
    rw [exprValidations]
    split
    · cases evalExpr r x with
      | error _ => exact filter_prefix_self (exprValidations_prefix _ _ _)
      | ok vx =>
        dsimp only
        cases unary .validateToken vx.payload with
        | error _ => rw [List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _)]; simp [hnot]
        | ok p => cases p with
          | text _ => rw [List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _)]; simp [hnot]
          | _ => exact filter_prefix_self (exprValidations_prefix _ _ _)
    · split
      · cases evalExpr r x with
        | error _ => exact filter_prefix_self (exprValidations_prefix _ _ _)
        | ok vx =>
          dsimp only
          cases unary op vx.payload with
          | ok _ => rw [List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _)]; simp [hnot]
          | error _ => rw [List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _)]; simp [hnot]
      · exact filter_prefix_self (exprValidations_prefix _ _ _)
  rw [← filt r₁,← filt r₂,veq]

theorem exprVal_bin_left {path r₁ r₂ ty l f g op x y}
    (veq : exprValidations path r₁ (.e ty l f g (.bin op x y)) =
      exprValidations path r₂ (.e ty l f g (.bin op x y))) :
    exprValidations (path ++ [0]) r₁ x = exprValidations (path ++ [0]) r₂ x := by
  have filt : ∀ r, (exprValidations path r (.e ty l f g (.bin op x y))).filter
      (fun pair => (path ++ [0]).isPrefixOf pair.1) = exprValidations (path ++ [0]) r x := by
    intro r
    rw [exprValidations]
    cases evalExpr r x with
    | error _ => exact filter_prefix_self (exprValidations_prefix _ _ _)
    | ok vx =>
      dsimp only
      split
      · exact filter_prefix_self (exprValidations_prefix _ _ _)
      · rw [List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _),
          filter_prefix_empty (by decide : 0 ≠ 1) (exprValidations_prefix _ _ _),List.append_nil]
  rw [← filt r₁,← filt r₂,veq]

theorem exprVal_bin_right {path r₁ r₂ ty l f g op x y vx₁ vx₂}
    (veq : exprValidations path r₁ (.e ty l f g (.bin op x y)) =
      exprValidations path r₂ (.e ty l f g (.bin op x y)))
    (ex₁ : evalExpr r₁ x = .ok vx₁) (ex₂ : evalExpr r₂ x = .ok vx₂)
    (hns₁ : ¬((op == .and && vx₁.payload == .bool false) || (op == .or && vx₁.payload == .bool true) ||
      (op == .default && vx₁.payload != .none)) = true)
    (hns₂ : ¬((op == .and && vx₂.payload == .bool false) || (op == .or && vx₂.payload == .bool true) ||
      (op == .default && vx₂.payload != .none)) = true) :
    exprValidations (path ++ [1]) r₁ y = exprValidations (path ++ [1]) r₂ y := by
  have hf := congrArg (List.filter fun pair => (path ++ [1]).isPrefixOf pair.1) veq
  rw [exprValidations,exprValidations,ex₁,ex₂] at hf
  dsimp only at hf
  simp only [hns₁,hns₂,Bool.false_eq_true,↓reduceIte] at hf
  rw [List.filter_append,List.filter_append,
    filter_prefix_empty (by decide : 1 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_empty (by decide : 1 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _)] at hf
  simpa using hf

theorem exprVal_ter_a {path r₁ r₂ ty l f g op a b c}
    (veq : exprValidations path r₁ (.e ty l f g (.ter op a b c)) =
      exprValidations path r₂ (.e ty l f g (.ter op a b c))) :
    exprValidations (path ++ [0]) r₁ a = exprValidations (path ++ [0]) r₂ a := by
  have filt : ∀ r, (exprValidations path r (.e ty l f g (.ter op a b c))).filter
      (fun pair => (path ++ [0]).isPrefixOf pair.1) = exprValidations (path ++ [0]) r a := by
    intro r
    rw [exprValidations]; dsimp only
    cases evalExpr r a with
    | error _ => exact filter_prefix_self (exprValidations_prefix _ _ _)
    | ok _ =>
      dsimp only
      cases evalExpr r b with
      | error _ =>
        rw [List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _),
          filter_prefix_empty (by decide : 0 ≠ 1) (exprValidations_prefix _ _ _),List.append_nil]
      | ok _ =>
        rw [List.filter_append,List.filter_append,filter_prefix_self (exprValidations_prefix _ _ _),
          filter_prefix_empty (by decide : 0 ≠ 1) (exprValidations_prefix _ _ _),
          filter_prefix_empty (by decide : 0 ≠ 2) (exprValidations_prefix _ _ _),
          List.append_nil,List.append_nil]
  rw [← filt r₁,← filt r₂,veq]

theorem exprVal_ter_b {path r₁ r₂ ty l f g op a b c va₁ va₂}
    (veq : exprValidations path r₁ (.e ty l f g (.ter op a b c)) =
      exprValidations path r₂ (.e ty l f g (.ter op a b c)))
    (ea₁ : evalExpr r₁ a = .ok va₁) (ea₂ : evalExpr r₂ a = .ok va₂) :
    exprValidations (path ++ [1]) r₁ b = exprValidations (path ++ [1]) r₂ b := by
  have filt : ∀ r va, evalExpr r a = .ok va →
      (exprValidations path r (.e ty l f g (.ter op a b c))).filter
        (fun pair => (path ++ [1]).isPrefixOf pair.1) = exprValidations (path ++ [1]) r b := by
    intro r va ha
    rw [exprValidations]; dsimp only; rw [ha]; dsimp only
    cases evalExpr r b with
    | error _ =>
      rw [List.filter_append,filter_prefix_empty (by decide : 1 ≠ 0) (exprValidations_prefix _ _ _),
        filter_prefix_self (exprValidations_prefix _ _ _),List.nil_append]
    | ok _ =>
      rw [List.filter_append,List.filter_append,
        filter_prefix_empty (by decide : 1 ≠ 0) (exprValidations_prefix _ _ _),
        filter_prefix_self (exprValidations_prefix _ _ _),
        filter_prefix_empty (by decide : 1 ≠ 2) (exprValidations_prefix _ _ _),
        List.nil_append,List.append_nil]
  rw [← filt r₁ va₁ ea₁,← filt r₂ va₂ ea₂,veq]

theorem exprVal_ter_c {path r₁ r₂ ty l f g op a b c va₁ va₂ vb₁ vb₂}
    (veq : exprValidations path r₁ (.e ty l f g (.ter op a b c)) =
      exprValidations path r₂ (.e ty l f g (.ter op a b c)))
    (ea₁ : evalExpr r₁ a = .ok va₁) (ea₂ : evalExpr r₂ a = .ok va₂)
    (eb₁ : evalExpr r₁ b = .ok vb₁) (eb₂ : evalExpr r₂ b = .ok vb₂) :
    exprValidations (path ++ [2]) r₁ c = exprValidations (path ++ [2]) r₂ c := by
  have hf := congrArg (List.filter fun pair => (path ++ [2]).isPrefixOf pair.1) veq
  rw [exprValidations,exprValidations] at hf
  dsimp only at hf
  rw [ea₁,ea₂] at hf
  dsimp only at hf
  rw [eb₁,eb₂] at hf
  rw [List.filter_append,List.filter_append,List.filter_append,List.filter_append,
    filter_prefix_empty (by decide : 2 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_empty (by decide : 2 ≠ 0) (exprValidations_prefix _ _ _),
    filter_prefix_empty (by decide : 2 ≠ 1) (exprValidations_prefix _ _ _),
    filter_prefix_empty (by decide : 2 ≠ 1) (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _),
    filter_prefix_self (exprValidations_prefix _ _ _)] at hf
  simpa using hf

private theorem intResult_ne_val (n : Int) : intResult n ≠ .error .validation := by
  unfold intResult; split <;> intro h <;> cases h

private theorem decimalResult_ne_val (n : Int) : decimalResult n ≠ .error .validation := by
  unfold decimalResult; split <;> intro h <;> cases h

private theorem dateResult_ne_val (n : Int) : dateResult n ≠ .error .validation := by
  unfold dateResult; split <;> intro h <;> cases h

private theorem timestampResult_ne_val (n : Int) : timestampResult n ≠ .error .validation := by
  unfold timestampResult; split <;> intro h <;> cases h

private theorem durationResult_ne_val (n : Int) : durationResult n ≠ .error .validation := by
  unfold durationResult; split <;> intro h <;> cases h

private theorem floatResult_ne_val (n d : Int) : floatResult n d ≠ .error .validation := by
  unfold floatResult
  split
  · intro h; cases h
  · dsimp only
    split
    · intro h; cases h
    · intro h; cases h

private theorem unary_ne_val (op : Unary) (p : Payload) (ne : op ≠ .validateToken) :
    unary op p ≠ .error .validation := by
  cases op
  all_goals try exact absurd rfl ne
  all_goals cases p <;> simp only [unary]
  all_goals first
    | exact intResult_ne_val _
    | exact decimalResult_ne_val _
    | exact floatResult_ne_val _ _
    | exact durationResult_ne_val _
    | (split <;> intro h <;> cases h)
    | (intro h; cases h)

private theorem binary_ne_val (op : Binary) (a b : Payload) :
    binary op a b ≠ .error .validation := by
  unfold binary
  split
  all_goals try (intro h; cases h)
  unfold arithmetic
  split
  · cases op <;> first
      | exact intResult_ne_val _
      | (dsimp only; split <;> first | (intro h; cases h) | exact intResult_ne_val _)
      | (intro h; cases h)
  · cases op <;> first
      | exact decimalResult_ne_val _
      | (dsimp only; split <;> first | (intro h; cases h) | exact decimalResult_ne_val _)
      | (intro h; cases h)
  · cases op <;> first | exact floatResult_ne_val _ _ | (intro h; cases h)
  · cases op <;> first | exact dateResult_ne_val _ | (intro h; cases h)
  · cases op <;> first | exact intResult_ne_val _ | (intro h; cases h)
  · cases op <;> first | exact timestampResult_ne_val _ | (intro h; cases h)
  · cases op <;> first | exact durationResult_ne_val _ | (intro h; cases h)
  · cases op <;> first | exact durationResult_ne_val _ | (intro h; cases h)
  · intro h; cases h

private theorem ternary_ne_val (op : Ternary) (a b c : Payload) :
    ternary op a b c ≠ .error .validation := by
  unfold ternary
  split
  all_goals try (intro h; cases h)
  split
  · intro h; cases h
  · split <;> intro h <;> cases h

private theorem exprValidations_un_err {path row ty l f g op x code}
    (ex : evalExpr row x = .error code) :
    exprValidations path row (.e ty l f g (.un op x)) = exprValidations (path ++ [0]) row x := by
  rw [exprValidations]
  split
  · rw [ex]
  · split
    · rw [ex]
    · rfl

theorem error_validation_mem {fs r e} (_h : aligned fs r) (valid : validExpr fs e = true)
    (path : List Nat) (err : evalExpr ((fs.map Field.name).zip r) e = .error .validation) :
    ∃ p, (p,.error .validation) ∈ exprValidations path ((fs.map Field.name).zip r) e := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) generalizing path with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨_,_,hsub⟩ := validExpr_parts valid
    cases term with
    | lit v => rw [evalExpr_lit] at err; cases err
    | field n =>
      rw [evalExpr_field] at err
      cases hl : ((fs.map Field.name).zip r).lookup n <;> simp [hl] at err
    | «if» c a b =>
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      rw [evalExpr_if] at err; rw [exprValidations]
      cases ec : evalExpr ((fs.map Field.name).zip r) c with
      | error code =>
        simp only [ec] at err ⊢; cases err
        exact ih c hc hsub.1 (path ++ [0]) ec
      | ok vc =>
        cases vc with | mk vty vp =>
        simp only [ec] at err ⊢
        cases vp with
        | bool bv =>
          cases bv
          · cases eb : evalExpr ((fs.map Field.name).zip r) b with
            | ok _ => simp only [eb] at err; cases err
            | error code =>
              simp only [eb] at err; cases err
              obtain ⟨p,hp⟩ := ih b hb hsub.2.2 (path ++ [2]) eb
              exact ⟨p,List.mem_append_right _ hp⟩
          · cases ea : evalExpr ((fs.map Field.name).zip r) a with
            | ok _ => simp only [ea] at err; cases err
            | error code =>
              simp only [ea] at err; cases err
              obtain ⟨p,hp⟩ := ih a ha hsub.2.1 (path ++ [1]) ea
              exact ⟨p,List.mem_append_right _ hp⟩
        | _ => cases err
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      rw [evalExpr_un] at err
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code =>
        simp only [ex] at err; cases err
        rw [exprValidations_un_err ex]
        exact ih x hx hsub (path ++ [0]) ex
      | ok vx =>
        simp only [ex] at err
        cases eu : unary op vx.payload with
        | ok _ => simp only [eu] at err; cases err
        | error code =>
          simp only [eu] at err; cases err
          by_cases hv : op = .validateToken
          · subst hv; rw [exprValidations]
            simp only [beq_self_eq_true,↓reduceIte,ex,eu]
            exact ⟨path,List.mem_append_right _ List.mem_cons_self⟩
          · exact absurd eu (unary_ne_val op vx.payload hv)
    | bucket x w =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      rw [evalExpr_bucket] at err; rw [exprValidations]
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code => simp only [ex] at err; cases err; exact ih x hx hsub (path ++ [0]) ex
      | ok vx =>
        simp only [ex] at err
        cases vp : vx.payload <;> simp only [vp] at err <;> try cases err
        rename_i n
        split at err
        · cases err
        · unfold intResult at err; split at err <;> cases err
    | round x n =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      rw [evalExpr_round] at err; rw [exprValidations]
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code => simp only [ex] at err; cases err; exact ih x hx hsub (path ++ [0]) ex
      | ok vx =>
        simp only [ex] at err
        cases vp : vx.payload <;> simp only [vp] at err <;> try cases err
        rename_i v
        unfold decimalResult at err; split at err <;> cases err
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      rw [evalExpr_bin] at err; rw [exprValidations]
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code => simp only [ex] at err ⊢; cases err; exact ih x hx hsub.1 (path ++ [0]) ex
      | ok vx =>
        simp only [ex] at err ⊢
        split at err
        · cases err
        · rename_i hns
          simp only [hns]
          cases ey : evalExpr ((fs.map Field.name).zip r) y with
          | error code =>
            simp only [ey] at err; cases err
            obtain ⟨p,hp⟩ := ih y hy hsub.2 (path ++ [1]) ey
            exact ⟨p,List.mem_append_right _ hp⟩
          | ok vy =>
            simp only [ey] at err
            cases eb : binary op vx.payload vy.payload with
            | ok _ => simp only [eb] at err; cases err
            | error code =>
              simp only [eb] at err; cases err
              exact absurd eb (binary_ne_val op vx.payload vy.payload)
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      rw [evalExpr_ter] at err; rw [exprValidations]; dsimp only
      cases ea : evalExpr ((fs.map Field.name).zip r) a with
      | error code => simp only [ea] at err ⊢; cases err; exact ih a ha hsub.1 (path ++ [0]) ea
      | ok va =>
        simp only [ea] at err ⊢
        cases eb : evalExpr ((fs.map Field.name).zip r) b with
        | error code =>
          simp only [eb] at err ⊢; cases err
          obtain ⟨p,hp⟩ := ih b hb hsub.2.1 (path ++ [1]) eb
          exact ⟨p,List.mem_append_right _ hp⟩
        | ok vb =>
          simp only [eb] at err ⊢
          cases ec : evalExpr ((fs.map Field.name).zip r) c with
          | error code =>
            simp only [ec] at err; cases err
            obtain ⟨p,hp⟩ := ih c hc hsub.2.2 (path ++ [2]) ec
            exact ⟨p,List.mem_append_right _ hp⟩
          | ok vc =>
            simp only [ec] at err
            cases et : ternary op va.payload vb.payload vc.payload with
            | ok _ => simp only [et] at err; cases err
            | error code =>
              simp only [et] at err; cases err
              exact absurd et (ternary_ne_val op va.payload vb.payload vc.payload)
    | interpolate s parts =>
      rw [evalExpr_interpolate,mapM_interp_attach] at err
      rw [exprValidations_interp]
      cases hm : parts.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r) pair.1).map fun v => display v.payload ++ pair.2) with
      | ok _ => simp only [hm] at err; cases err
      | error code =>
        simp only [hm] at err; cases err
        have step : ∀ (xs : List (Expr × String)) (k : Nat),
            (∀ p ∈ xs, sizeOf p.1 < sizeOf (Expr.e ty l f g (.interpolate s parts)) ∧ validExpr fs p.1 = true) →
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r) pair.1).map fun v => display v.payload ++ pair.2) = .error .validation →
            ∃ p, (p,.error .validation) ∈ (interpFold path ((fs.map Field.name).zip r) (xs.zipIdx k) (false,[])).2 := by
          intro xs
          induction xs with
          | nil => intro _ _ hm'; cases hm'
          | cons hd tl iht =>
            intro k hxs hm'
            rw [List.zipIdx_cons]
            rw [List.mapM_cons] at hm'
            obtain ⟨hlt,hv⟩ := hxs hd List.mem_cons_self
            cases eh : evalExpr ((fs.map Field.name).zip r) hd.1 with
            | error c =>
              rw [eh] at hm'; simp only [Bind.bind,Except.bind,Except.map] at hm'; cases hm'
              rw [interpFold_cons_err path _ (hd,k) _ .validation eh]
              exact ih hd.1 hlt hv (path ++ [k]) eh
            | ok v =>
              cases mt : tl.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r) pair.1).map fun v => display v.payload ++ pair.2) with
              | ok _ => rw [eh,mt] at hm'; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map] at hm'; cases hm'
              | error c =>
                rw [eh,mt] at hm'; simp only [Bind.bind,Except.bind,Except.map] at hm'; cases hm'
                rw [interpFold_cons_ok path _ (hd,k) _ v eh]
                obtain ⟨p,hp⟩ := iht (k + 1) (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) mt
                exact ⟨p,List.mem_append_right _ hp⟩
        exact step parts 0 (fun p hp => ⟨by have := List.sizeOf_lt_of_mem hp; cases p; simp at this ⊢; omega,hsub p hp⟩) hm

theorem ne_validation_no_err {fs r e} (_h : aligned fs r) (valid : validExpr fs e = true)
    (path : List Nat) (hne : evalExpr ((fs.map Field.name).zip r) e ≠ .error .validation) :
    ∀ pair ∈ exprValidations path ((fs.map Field.name).zip r) e, pair.2 ≠ .error .validation := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) generalizing path with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨_,_,hsub⟩ := validExpr_parts valid
    cases term with
    | lit _ | field _ => simp [exprValidations]
    | «if» c a b =>
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      rw [evalExpr_if] at hne; rw [exprValidations]
      cases ec : evalExpr ((fs.map Field.name).zip r) c with
      | error code =>
        simp only [ec] at hne ⊢
        exact ih c hc hsub.1 (path ++ [0]) (by rw [ec]; exact hne)
      | ok vc =>
        cases vc with | mk vty vp =>
        simp only [ec] at hne ⊢
        have ic := ih c hc hsub.1 (path ++ [0]) (by rw [ec]; intro x; cases x)
        cases vp with
        | bool bv =>
          cases bv
          · intro pair mem
            rcases List.mem_append.mp mem with h1|h2
            · exact ic pair h1
            · apply ih b hb hsub.2.2 (path ++ [2]) _ pair h2
              intro eb; rw [eb] at hne; exact hne rfl
          · intro pair mem
            rcases List.mem_append.mp mem with h1|h2
            · exact ic pair h1
            · apply ih a ha hsub.2.1 (path ++ [1]) _ pair h2
              intro ea; rw [ea] at hne; exact hne rfl
        | _ => exact ic
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      rw [evalExpr_un] at hne
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code =>
        simp only [ex] at hne
        rw [exprValidations_un_err ex]
        exact ih x hx hsub (path ++ [0]) (by rw [ex]; exact hne)
      | ok vx =>
        simp only [ex] at hne
        have ix := ih x hx hsub (path ++ [0]) (by rw [ex]; intro z; cases z)
        rw [exprValidations]
        split
        · rename_i hv; have hv' : op = .validateToken := beq_iff_eq.mp hv; subst hv'
          simp only [ex]
          cases eu : unary .validateToken vx.payload with
          | error code =>
            simp only [eu] at hne ⊢
            intro pair mem
            rcases List.mem_append.mp mem with h1|h2
            · exact ix pair h1
            · simp at h2; rw [h2]; intro eq; cases eq; exact hne rfl
          | ok p =>
            cases p with
            | text s =>
              intro pair mem
              rcases List.mem_append.mp mem with h1|h2
              · exact ix pair h1
              · simp at h2; rw [h2]; intro eq; cases eq
            | _ => exact ix
        · rename_i hnv
          have hnv' : op ≠ .validateToken := by simpa using hnv
          split
          · simp only [ex]
            cases eu : unary op vx.payload with
            | ok p =>
              intro pair mem
              rcases List.mem_append.mp mem with h1|h2
              · exact ix pair h1
              · simp at h2; rw [h2]; intro eq; cases eq
            | error code =>
              intro pair mem
              rcases List.mem_append.mp mem with h1|h2
              · exact ix pair h1
              · simp at h2; rw [h2]; intro eq; cases eq; exact unary_ne_val op vx.payload hnv' eu
          · exact ix
    | bucket x w =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      rw [evalExpr_bucket] at hne; rw [exprValidations]
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code => simp only [ex] at hne; exact ih x hx hsub (path ++ [0]) (by rw [ex]; exact hne)
      | ok _ => exact ih x hx hsub (path ++ [0]) (by rw [ex]; intro z; cases z)
    | round x n =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      rw [evalExpr_round] at hne; rw [exprValidations]
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code => simp only [ex] at hne; exact ih x hx hsub (path ++ [0]) (by rw [ex]; exact hne)
      | ok _ => exact ih x hx hsub (path ++ [0]) (by rw [ex]; intro z; cases z)
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      rw [evalExpr_bin] at hne; rw [exprValidations]
      cases ex : evalExpr ((fs.map Field.name).zip r) x with
      | error code => simp only [ex] at hne ⊢; exact ih x hx hsub.1 (path ++ [0]) (by rw [ex]; exact hne)
      | ok vx =>
        simp only [ex] at hne ⊢
        have ix := ih x hx hsub.1 (path ++ [0]) (by rw [ex]; intro z; cases z)
        split at hne
        · rename_i hs; simp only [hs,↓reduceIte]; exact ix
        · rename_i hns; simp only [hns]
          intro pair mem
          rcases List.mem_append.mp mem with h1|h2
          · exact ix pair h1
          · apply ih y hy hsub.2 (path ++ [1]) _ pair h2
            intro ey; rw [ey] at hne; exact hne rfl
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      rw [evalExpr_ter] at hne; rw [exprValidations]; dsimp only
      cases ea : evalExpr ((fs.map Field.name).zip r) a with
      | error code => simp only [ea] at hne ⊢; exact ih a ha hsub.1 (path ++ [0]) (by rw [ea]; exact hne)
      | ok va =>
        simp only [ea] at hne ⊢
        have ia := ih a ha hsub.1 (path ++ [0]) (by rw [ea]; intro z; cases z)
        cases eb : evalExpr ((fs.map Field.name).zip r) b with
        | error code =>
          simp only [eb] at hne ⊢
          intro pair mem
          rcases List.mem_append.mp mem with h1|h2
          · exact ia pair h1
          · exact ih b hb hsub.2.1 (path ++ [1]) (by rw [eb]; exact hne) pair h2
        | ok vb =>
          simp only [eb] at hne ⊢
          have ib := ih b hb hsub.2.1 (path ++ [1]) (by rw [eb]; intro z; cases z)
          intro pair mem
          rcases List.mem_append.mp mem with h1|h2
          · rcases List.mem_append.mp h1 with h1a|h1b
            · exact ia pair h1a
            · exact ib pair h1b
          · apply ih c hc hsub.2.2 (path ++ [2]) _ pair h2
            intro ec; rw [ec] at hne; exact hne rfl
    | interpolate s parts =>
      rw [evalExpr_interpolate,mapM_interp_attach] at hne
      rw [exprValidations_interp]
      have step : ∀ (xs : List (Expr × String)) (k : Nat),
          (∀ p ∈ xs, sizeOf p.1 < sizeOf (Expr.e ty l f g (.interpolate s parts)) ∧ validExpr fs p.1 = true) →
          xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r) pair.1).map fun v => display v.payload ++ pair.2) ≠ .error .validation →
          ∀ pair ∈ (interpFold path ((fs.map Field.name).zip r) (xs.zipIdx k) (false,[])).2, pair.2 ≠ .error .validation := by
        intro xs
        induction xs with
        | nil => intro _ _ _ pair mem; simp [interpFold] at mem
        | cons hd tl iht =>
          intro k hxs hm'
          rw [List.zipIdx_cons]
          rw [List.mapM_cons] at hm'
          obtain ⟨hlt,hv⟩ := hxs hd List.mem_cons_self
          cases eh : evalExpr ((fs.map Field.name).zip r) hd.1 with
          | error c =>
            rw [interpFold_cons_err path _ (hd,k) _ c eh]
            apply ih hd.1 hlt hv (path ++ [k])
            intro eqv; rw [eqv] at eh; cases eh
            rw [eqv] at hm'; exact hm' rfl
          | ok v =>
            rw [interpFold_cons_ok path _ (hd,k) _ v eh]
            intro pair mem
            rcases List.mem_append.mp mem with h1|h2
            · exact ih hd.1 hlt hv (path ++ [k]) (by rw [eh]; intro z; cases z) pair h1
            · apply iht (k + 1) (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) _ pair h2
              intro mt; rw [eh,mt] at hm'; exact hm' rfl
      refine step parts 0 (fun p hp => ⟨by have := List.sizeOf_lt_of_mem hp; cases p; simp at this ⊢; omega,hsub p hp⟩) ?_
      intro hm; rw [hm] at hne; exact hne rfl

theorem expr_val_error_iff {fs r₁ r₂ e path}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂) (valid : validExpr fs e = true)
    (veq : exprValidations path ((fs.map Field.name).zip r₁) e =
      exprValidations path ((fs.map Field.name).zip r₂) e) :
    evalExpr ((fs.map Field.name).zip r₁) e = .error .validation ↔
      evalExpr ((fs.map Field.name).zip r₂) e = .error .validation := by
  constructor
  · intro e₁
    obtain ⟨p,hp⟩ := error_validation_mem h₁ valid path e₁
    rw [veq] at hp
    by_cases e₂ : evalExpr ((fs.map Field.name).zip r₂) e = .error .validation
    · exact e₂
    · exact absurd rfl (ne_validation_no_err h₂ valid path e₂ _ hp)
  · intro e₂
    obtain ⟨p,hp⟩ := error_validation_mem h₂ valid path e₂
    rw [← veq] at hp
    by_cases e₁ : evalExpr ((fs.map Field.name).zip r₁) e = .error .validation
    · exact e₁
    · exact absurd rfl (ne_validation_no_err h₁ valid path e₁ _ hp)

end DanaCore
