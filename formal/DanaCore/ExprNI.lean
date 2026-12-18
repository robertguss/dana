import DanaCore.ExprEval

namespace DanaCore

theorem expr_ni_conf_val (L : TagSet) {fs r₁ r₂ e v₁ v₂}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (eq : projRow (confLevel L) fs r₁ = projRow (confLevel L) fs r₂)
    (valid : validExpr fs e = true) (low : e.label.within L = true)
    (ev₁ : evalExpr ((fs.map Field.name).zip r₁) e = .ok v₁)
    (ev₂ : evalExpr ((fs.map Field.name).zip r₂) e = .ok v₂) : v₁ = v₂ := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) generalizing v₁ v₂ with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨hty,hann,hsub⟩ := validExpr_parts valid
    dsimp only [Expr.label] at low
    cases term with
    | lit v =>
      rw [evalExpr_lit] at ev₁ ev₂; cases ev₁; cases ev₂; rfl
    | field n =>
      simp [termType] at hty
      cases hf : fs.find? (·.name == n) with
      | none => simp [hf] at hty
      | some fld =>
        simp [annotations,hf] at hann
        obtain ⟨rfl,_,_⟩ := hann
        have lk := projRow_lookup (confLevel L) h₁.1 h₂.1 eq hf low
        rw [evalExpr_field] at ev₁ ev₂
        rw [lk] at ev₁
        cases hl : ((fs.map Field.name).zip r₂).lookup n <;> simp [hl] at ev₁ ev₂
        exact ev₁.symm.trans ev₂
    | «if» c a b =>
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨rfl,_,_⟩ := hann
      simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at low
      rw [evalExpr_if] at ev₁ ev₂
      cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c <;> simp only [ec₁] at ev₁ <;> try cases ev₁
      cases ec₂ : evalExpr ((fs.map Field.name).zip r₂) c <;> simp only [ec₂] at ev₂ <;> try cases ev₂
      rename_i vc₁ vc₂
      have eqc := ih c hc hsub.1 low.1.1 ec₁ ec₂
      subst eqc
      cases vp : vc₁.payload with
      | bool bv =>
        simp only [vp] at ev₁ ev₂
        cases bv
        · cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b <;> simp only [eb₁] at ev₁ <;> try cases ev₁
          cases eb₂ : evalExpr ((fs.map Field.name).zip r₂) b <;> simp only [eb₂] at ev₂ <;> try cases ev₂
          rename_i vb₁ vb₂
          have eqb := ih b hb hsub.2.2 low.2 eb₁ eb₂
          subst eqb; rfl
        · cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a <;> simp only [ea₁] at ev₁ <;> try cases ev₁
          cases ea₂ : evalExpr ((fs.map Field.name).zip r₂) a <;> simp only [ea₂] at ev₂ <;> try cases ev₂
          rename_i va₁ va₂
          have eqa := ih a ha hsub.2.1 low.1.2 ea₁ ea₂
          subst eqa; rfl
      | _ => simp only [vp] at ev₁; cases ev₁
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      have xl : x.label.within L = true := by
        simp [annotations,exprChildren] at hann
        obtain ⟨rfl,_,_⟩ := hann
        split at low
        · have h1 : (bottom.join x.label).within L = true := low
          simpa using h1
        · simpa using low
      rw [evalExpr_un] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      have eqx := ih x hx hsub xl ex₁ ex₂
      subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
    | bucket x w =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨rfl,_,_⟩ := hann
      have xl : x.label.within L = true := by simpa using low
      rw [evalExpr_bucket] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      have eqx := ih x hx hsub xl ex₁ ex₂
      subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
    | round x n =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨rfl,_,_⟩ := hann
      have xl : x.label.within L = true := by simpa using low
      rw [evalExpr_round] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      have eqx := ih x hx hsub xl ex₁ ex₂
      subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have xyl : x.label.within L = true ∧ y.label.within L = true := by
        cases op <;> simp [annotations,exprChildren,binaryArithFallible] at hann
        all_goals
          obtain ⟨rfl,_,_⟩ := hann
          simpa [Bool.and_eq_true] using low
      rw [evalExpr_bin] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      have eqx := ih x hx hsub.1 xyl.1 ex₁ ex₂
      subst eqx
      split at ev₁
      · rename_i hs; simp only [hs,↓reduceIte] at ev₂; rw [ev₁] at ev₂; cases ev₂; rfl
      · rename_i hns; simp only [hns] at ev₂
        cases ey₁ : evalExpr ((fs.map Field.name).zip r₁) y <;> simp only [ey₁] at ev₁ <;> try cases ev₁
        cases ey₂ : evalExpr ((fs.map Field.name).zip r₂) y <;> simp only [ey₂] at ev₂ <;> try cases ev₂
        have eqy := ih y hy hsub.2 xyl.2 ey₁ ey₂
        subst eqy; rw [ev₁] at ev₂; cases ev₂; rfl
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨rfl,_,_⟩ := hann
      simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at low
      rw [evalExpr_ter] at ev₁ ev₂
      cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a <;> simp only [ea₁] at ev₁ <;> try cases ev₁
      cases ea₂ : evalExpr ((fs.map Field.name).zip r₂) a <;> simp only [ea₂] at ev₂ <;> try cases ev₂
      have eqa := ih a ha hsub.1 low.1.1 ea₁ ea₂
      subst eqa
      cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b <;> simp only [eb₁] at ev₁ <;> try cases ev₁
      cases eb₂ : evalExpr ((fs.map Field.name).zip r₂) b <;> simp only [eb₂] at ev₂ <;> try cases ev₂
      have eqb := ih b hb hsub.2.1 low.1.2 eb₁ eb₂
      subst eqb
      cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c <;> simp only [ec₁] at ev₁ <;> try cases ev₁
      cases ec₂ : evalExpr ((fs.map Field.name).zip r₂) c <;> simp only [ec₂] at ev₂ <;> try cases ev₂
      have eqc := ih c hc hsub.2.2 low.2 ec₁ ec₂
      subst eqc; rw [ev₁] at ev₂; cases ev₂; rfl
    | interpolate s parts =>
      have hsub' := hsub
      simp [annotations,exprChildren] at hann
      obtain ⟨hl,_,_⟩ := hann
      rw [← hl] at low
      have allLow : ∀ p ∈ parts, p.1.label.within L = true := by
        have hkeep := (foldl_join_keep (confLevel L) (parts.map Prod.fst) Expr.label bottom).mp low
        intro p hp
        exact hkeep.2 p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
      rw [evalExpr_interpolate] at ev₁ ev₂
      cases hm₁ : parts.attach.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.val.1).map fun v => display v.payload ++ pair.val.2) <;>
        simp only [hm₁] at ev₁ <;> try cases ev₁
      cases hm₂ : parts.attach.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.val.1).map fun v => display v.payload ++ pair.val.2) <;>
        simp only [hm₂] at ev₂ <;> try cases ev₂
      rename_i ps₁ ps₂
      have eqps : ps₁ = ps₂ := by
        have step : ∀ (xs : List {p // p ∈ parts}) {a b},
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.val.1).map fun v => display v.payload ++ pair.val.2) = .ok a →
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.val.1).map fun v => display v.payload ++ pair.val.2) = .ok b →
            a = b := by
          intro xs
          induction xs with
          | nil => intro a b ha hb; cases ha; cases hb; rfl
          | cons hd tl iht =>
            intro a b ha hb
            rw [List.mapM_cons] at ha hb
            cases e₁ : evalExpr ((fs.map Field.name).zip r₁) hd.val.1 <;>
              cases t₁ : tl.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.val.1).map fun v => display v.payload ++ pair.val.2) <;>
              (rw [e₁,t₁] at ha; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map] at ha; try cases ha)
            cases e₂ : evalExpr ((fs.map Field.name).zip r₂) hd.val.1 <;>
              cases t₂ : tl.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.val.1).map fun v => display v.payload ++ pair.val.2) <;>
              (rw [e₂,t₂] at hb; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map] at hb; try cases hb)
            have hlt : sizeOf hd.val.1 < sizeOf (Expr.e ty l f g (.interpolate s parts)) := by
              have := List.sizeOf_lt_of_mem hd.property
              cases hd with | mk p _ => cases p; simp at this ⊢; omega
            have eqhd := ih hd.val.1 hlt (hsub' hd.val hd.property) (allLow hd.val hd.property) e₁ e₂
            subst eqhd
            rw [iht t₁ t₂]
        exact step parts.attach hm₁ hm₂
      subst eqps; rfl

theorem expr_ni_conf_err (L : TagSet) {fs r₁ r₂ e}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (eq : projRow (confLevel L) fs r₁ = projRow (confLevel L) fs r₂)
    (valid : validExpr fs e = true) (lowF : e.failure.within L = true) :
    ∀ code, evalExpr ((fs.map Field.name).zip r₁) e = .error code →
      evalExpr ((fs.map Field.name).zip r₂) e = .error code := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) generalizing r₁ r₂ with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨hty,hann,hsub⟩ := validExpr_parts valid
    dsimp only [Expr.failure] at lowF
    intro code err₁
    cases term with
    | lit v => rw [evalExpr_lit] at err₁; cases err₁
    | field n =>
      have := eval_error_cases h₁ valid err₁
      rw [evalExpr_field] at err₁
      cases hl : ((fs.map Field.name).zip r₁).lookup n <;> simp [hl] at err₁
      subst code; cases this <;> contradiction
    | «if» c a b =>
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,rfl,_⟩ := hann
      simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
      rw [evalExpr_if] at err₁ ⊢
      cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c with
      | error ec =>
        simp only [ec₁] at err₁; cases err₁
        rw [ih c hc h₁ h₂ eq hsub.1 lowF.1.1.1 code ec₁]
      | ok vc₁ =>
        simp only [ec₁] at err₁
        cases ec₂ : evalExpr ((fs.map Field.name).zip r₂) c with
        | error ec =>
          have contra := ih c hc h₂ h₁ eq.symm hsub.1 lowF.1.1.1 ec ec₂
          rw [contra] at ec₁; cases ec₁
        | ok vc₂ =>
          have eqc := expr_ni_conf_val L h₁ h₂ eq hsub.1 lowF.2 ec₁ ec₂
          subst eqc
          cases vp : vc₁.payload with
          | bool bv =>
            simp only [vp] at err₁ ⊢
            cases bv
            · cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b <;> simp only [eb₁] at err₁ <;> try cases err₁
              simp only [ih b hb h₁ h₂ eq hsub.2.2 lowF.1.2 code eb₁]; rfl
            · cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a <;> simp only [ea₁] at err₁ <;> try cases err₁
              simp only [ih a ha h₁ h₂ eq hsub.2.1 lowF.1.1.2 code ea₁]; rfl
          | _ =>
            have sc := safe_value (expression_sound _ _ (aligned_bindings h₁) c hsub.1) ec₁
            simp [termType] at hty
            have := sc.2; rw [hty.1.1,vp] at this; simp [conforms] at this
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      have xf : x.failure.within L = true := by
        simp [annotations,exprChildren] at hann
        obtain ⟨_,rfl,_⟩ := hann
        split at lowF <;> simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
        · exact lowF.1
        · exact lowF
      rw [evalExpr_un] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error ec =>
        simp only [ex₁] at err₁; cases err₁
        rw [ih x hx h₁ h₂ eq hsub xf code ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error ec =>
          have contra := ih x hx h₂ h₁ eq.symm hsub xf ec ex₂
          rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          cases eu : unary op vx₁.payload with
          | ok _ => simp only [eu] at err₁; cases err₁
          | error ec =>
            simp only [eu] at err₁; cases err₁
            have xl : x.label.within L = true := by
              by_cases hfall : (isValidation op || unaryArithFallible op x.ty.base) = true
              · simp [annotations,exprChildren,hfall] at hann
                obtain ⟨_,rfl,_⟩ := hann
                simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
                exact lowF.2
              · simp only [Bool.or_eq_true,not_or] at hfall
                have hnv : isValidation op = false := Bool.eq_false_iff.mpr hfall.1
                have hna : unaryArithFallible op x.ty.base = false := Bool.eq_false_iff.mpr hfall.2
                have sx := safe_value (expression_sound _ _ (aligned_bindings h₁) x hsub) ex₁
                obtain ⟨_,hok⟩ := unary_non_arith_ok hty sx.2 hna hnv
                rw [hok] at eu; cases eu
            have eqx := expr_ni_conf_val L h₁ h₂ eq hsub xl ex₁ ex₂
            subst eqx; simp only [eu]; rfl
    | bucket x w =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,rfl,_⟩ := hann
      simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
      rw [evalExpr_bucket] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error ec => simp only [ex₁] at err₁; cases err₁; rw [ih x hx h₁ h₂ eq hsub lowF.1 code ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error ec =>
          have contra := ih x hx h₂ h₁ eq.symm hsub lowF.1 ec ex₂
          rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          have eqx := expr_ni_conf_val L h₁ h₂ eq hsub lowF.2 ex₁ ex₂
          subst eqx; exact err₁
    | round x n =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,rfl,_⟩ := hann
      simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
      rw [evalExpr_round] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error ec => simp only [ex₁] at err₁; cases err₁; rw [ih x hx h₁ h₂ eq hsub lowF.1 code ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error ec =>
          have contra := ih x hx h₂ h₁ eq.symm hsub lowF.1 ec ex₂
          rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          have eqx := expr_ni_conf_val L h₁ h₂ eq hsub lowF.2 ex₁ ex₂
          subst eqx; exact err₁
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have xyf : x.failure.within L = true ∧ y.failure.within L = true := by
        cases op <;> simp [annotations,exprChildren,binaryArithFallible] at hann
        all_goals
          obtain ⟨_,rfl,_⟩ := hann
          simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
          first | exact lowF | exact lowF.1
      rw [evalExpr_bin] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error ec => simp only [ex₁] at err₁; cases err₁; rw [ih x hx h₁ h₂ eq hsub.1 xyf.1 code ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error ec =>
          have contra := ih x hx h₂ h₁ eq.symm hsub.1 xyf.1 ec ex₂
          rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          have eqx_if_short : [Binary.and,.or,.default].contains op = true → vx₁ = vx₂ := by
            intro hsc
            have xl : x.label.within L = true := by
              cases op <;> simp at hsc <;> simp [annotations,exprChildren] at hann
              all_goals
                obtain ⟨_,rfl,_⟩ := hann
                simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
                exact lowF.2
            exact expr_ni_conf_val L h₁ h₂ eq hsub.1 xl ex₁ ex₂
          have hshort_eq : ((op == .and && vx₁.payload == .bool false) || (op == .or && vx₁.payload == .bool true) ||
              (op == .default && vx₁.payload != .none)) =
              ((op == .and && vx₂.payload == .bool false) || (op == .or && vx₂.payload == .bool true) ||
              (op == .default && vx₂.payload != .none)) := by
            by_cases hsc : [Binary.and,.or,.default].contains op = true
            · rw [eqx_if_short hsc]
            · cases op <;> simp at hsc <;> rfl
          split at err₁
          · cases err₁
          · rename_i hns₁
            have hns₂ : ¬((op == .and && vx₂.payload == .bool false) || (op == .or && vx₂.payload == .bool true) ||
                (op == .default && vx₂.payload != .none)) = true := by rw [← hshort_eq]; exact hns₁
            simp only [hns₂]
            cases ey₁ : evalExpr ((fs.map Field.name).zip r₁) y with
            | error ec => simp only [ey₁] at err₁; cases err₁; simp only [ih y hy h₁ h₂ eq hsub.2 xyf.2 code ey₁,Bool.false_eq_true,↓reduceIte]
            | ok vy₁ =>
              simp only [ey₁] at err₁
              cases ey₂ : evalExpr ((fs.map Field.name).zip r₂) y with
              | error ec =>
                have contra := ih y hy h₂ h₁ eq.symm hsub.2 xyf.2 ec ey₂
                rw [contra] at ey₁; cases ey₁
              | ok vy₂ =>
                by_cases haop : binaryArithFallible op = true
                · have xyl : x.label.within L = true ∧ y.label.within L = true := by
                    cases op <;> simp [binaryArithFallible] at haop <;> simp [annotations,exprChildren,binaryArithFallible] at hann
                    all_goals
                      obtain ⟨_,rfl,_⟩ := hann
                      simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
                      exact lowF.2
                  have eqx := expr_ni_conf_val L h₁ h₂ eq hsub.1 xyl.1 ex₁ ex₂
                  have eqy := expr_ni_conf_val L h₁ h₂ eq hsub.2 xyl.2 ey₁ ey₂
                  subst eqx; subst eqy; exact err₁
                · have sx := safe_value (expression_sound _ _ (aligned_bindings h₁) x hsub.1) ex₁
                  have sy := safe_value (expression_sound _ _ (aligned_bindings h₁) y hsub.2) ey₁
                  obtain ⟨_,hok⟩ := binary_non_arith_ok hty sx.2 sy.2 (Bool.eq_false_iff.mpr haop)
                  rw [hok] at err₁; cases err₁
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,rfl,_⟩ := hann
      simp only [label_within_join,within_bottom,Bool.and_eq_true,Bool.true_and] at lowF
      rw [evalExpr_ter] at err₁ ⊢
      cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a with
      | error ec => simp only [ea₁] at err₁; cases err₁; rw [ih a ha h₁ h₂ eq hsub.1 lowF.1.1 code ea₁]
      | ok va₁ =>
        simp only [ea₁] at err₁
        cases ea₂ : evalExpr ((fs.map Field.name).zip r₂) a with
        | error ec =>
          have contra := ih a ha h₂ h₁ eq.symm hsub.1 lowF.1.1 ec ea₂
          rw [contra] at ea₁; cases ea₁
        | ok va₂ =>
          cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b with
          | error ec => simp only [eb₁] at err₁; cases err₁; simp only [ih b hb h₁ h₂ eq hsub.2.1 lowF.1.2 code eb₁]
          | ok vb₁ =>
            simp only [eb₁] at err₁
            cases eb₂ : evalExpr ((fs.map Field.name).zip r₂) b with
            | error ec =>
              have contra := ih b hb h₂ h₁ eq.symm hsub.2.1 lowF.1.2 ec eb₂
              rw [contra] at eb₁; cases eb₁
            | ok vb₂ =>
              cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c with
              | error ec => simp only [ec₁] at err₁; cases err₁; simp only [ih c hc h₁ h₂ eq hsub.2.2 lowF.2 code ec₁]
              | ok vc₁ =>
                simp only [ec₁] at err₁
                have sa := safe_value (expression_sound _ _ (aligned_bindings h₁) a hsub.1) ea₁
                have sb := safe_value (expression_sound _ _ (aligned_bindings h₁) b hsub.2.1) eb₁
                have sc := safe_value (expression_sound _ _ (aligned_bindings h₁) c hsub.2.2) ec₁
                obtain ⟨_,hok⟩ := ternary_ok hty sa.2 sb.2 sc.2
                rw [hok] at err₁; cases err₁
    | interpolate s parts =>
      have hsub' := hsub
      simp [annotations,exprChildren] at hann
      obtain ⟨_,hf,_⟩ := hann
      rw [← hf] at lowF
      have allLowF : ∀ p ∈ parts, p.1.failure.within L = true := by
        have hkeep := (foldl_join_keep (confLevel L) (parts.map Prod.fst) Expr.failure bottom).mp lowF
        intro p hp
        exact hkeep.2 p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
      rw [evalExpr_interpolate] at err₁ ⊢
      cases hm₁ : parts.attach.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.val.1).map fun v => display v.payload ++ pair.val.2) with
      | ok _ => simp only [hm₁] at err₁; cases err₁
      | error ec =>
        simp only [hm₁] at err₁; cases err₁
        have step : ∀ (xs : List {p // p ∈ parts}),
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.val.1).map fun v => display v.payload ++ pair.val.2) = .error code →
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.val.1).map fun v => display v.payload ++ pair.val.2) = .error code := by
          intro xs
          induction xs with
          | nil => intro h; cases h
          | cons hd tl iht =>
            intro h
            rw [List.mapM_cons] at h ⊢
            have hlt : sizeOf hd.val.1 < sizeOf (Expr.e ty l f g (.interpolate s parts)) := by
              have := List.sizeOf_lt_of_mem hd.property
              cases hd with | mk p _ => cases p; simp at this ⊢; omega
            cases e₁ : evalExpr ((fs.map Field.name).zip r₁) hd.val.1 with
            | error c' =>
              rw [e₁] at h; simp only [Bind.bind,Except.bind,Except.map] at h; cases h
              rw [ih hd.val.1 hlt h₁ h₂ eq (hsub' hd.val hd.property) (allLowF hd.val hd.property) code e₁]
              rfl
            | ok _ =>
              cases t₁ : tl.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.val.1).map fun v => display v.payload ++ pair.val.2) with
              | ok _ => rw [e₁,t₁] at h; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map] at h; cases h
              | error c' =>
                rw [e₁,t₁] at h; simp only [Bind.bind,Except.bind,Except.map] at h; cases h
                cases e₂ : evalExpr ((fs.map Field.name).zip r₂) hd.val.1 with
                | error c'' =>
                  have contra := ih hd.val.1 hlt h₂ h₁ eq.symm (hsub' hd.val hd.property) (allLowF hd.val hd.property) c'' e₂
                  rw [contra] at e₁; cases e₁
                | ok _ =>
                  rw [iht t₁]; rfl
        rw [step parts.attach hm₁]; rfl

theorem expr_ni_conf (L : TagSet) {fs r₁ r₂ e}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (eq : projRow (confLevel L) fs r₁ = projRow (confLevel L) fs r₂)
    (valid : validExpr fs e = true) :
    (e.label.within L = true → ∀ v₁ v₂,
      evalExpr ((fs.map Field.name).zip r₁) e = .ok v₁ →
      evalExpr ((fs.map Field.name).zip r₂) e = .ok v₂ → v₁ = v₂) ∧
    (e.failure.within L = true → ∀ code,
      evalExpr ((fs.map Field.name).zip r₁) e = .error code ↔
      evalExpr ((fs.map Field.name).zip r₂) e = .error code) :=
  ⟨fun low _ _ ev₁ ev₂ => expr_ni_conf_val L h₁ h₂ eq valid low ev₁ ev₂,
   fun lowF code => ⟨expr_ni_conf_err L h₁ h₂ eq valid lowF code,
     expr_ni_conf_err L h₂ h₁ eq.symm valid lowF code⟩⟩

end DanaCore
