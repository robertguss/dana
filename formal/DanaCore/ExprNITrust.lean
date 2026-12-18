import DanaCore.ExprNITrustVal

namespace DanaCore

theorem expr_ni_trust_arith {fs r₁ r₂ e path}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (eq : projRow trustLevel fs r₁ = projRow trustLevel fs r₂)
    (valid : validExpr fs e = true) (tr : (exprUnvalidatedFail e).2 = .trusted)
    (veq : exprValidations path ((fs.map Field.name).zip r₁) e =
      exprValidations path ((fs.map Field.name).zip r₂) e)
    (err₁ : evalExpr ((fs.map Field.name).zip r₁) e = .error .arithmetic) :
    evalExpr ((fs.map Field.name).zip r₂) e = .error .arithmetic := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) generalizing r₁ r₂ path with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨hty,_,hsub⟩ := validExpr_parts valid
    cases term with
    | lit v => rw [evalExpr_lit] at err₁; cases err₁
    | field n =>
      rw [evalExpr_field] at err₁
      cases hl : ((fs.map Field.name).zip r₁).lookup n <;> simp [hl] at err₁
    | «if» c a b =>
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      rw [exprUnvalidatedFail.eq_def] at tr
      simp only [maxTrust_trusted_iff] at tr
      obtain ⟨trc,tra,trb,trcl⟩ := tr
      have veqc := exprVal_if_cond veq
      rw [evalExpr_if] at err₁ ⊢
      cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c with
      | error code =>
        simp only [ec₁] at err₁; cases err₁
        rw [ih c hc h₁ h₂ eq hsub.1 trc veqc ec₁]
      | ok vc₁ =>
        simp only [ec₁] at err₁
        cases ec₂ : evalExpr ((fs.map Field.name).zip r₂) c with
        | error code =>
          rcases eval_error_cases h₂ hsub.1 ec₂ with rfl|rfl
          · rfl
          · have contra := (expr_val_error_iff h₁ h₂ hsub.1 veqc).mpr ec₂
            rw [contra] at ec₁; cases ec₁
        | ok vc₂ =>
          have hmay : ((exprUnvalidatedFail a).1 || (exprUnvalidatedFail b).1) = true := by
            cases vp : vc₁.payload with
            | bool bv =>
              simp only [vp] at err₁
              cases bv
              · cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b with
                | ok _ => simp only [eb₁] at err₁; cases err₁
                | error code =>
                  simp only [eb₁] at err₁; cases err₁
                  cases hcb : (exprUnvalidatedFail b).1
                  · exact absurd eb₁ (no_arith_when_false h₁ hsub.2.2 hcb)
                  · simp
              · cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a with
                | ok _ => simp only [ea₁] at err₁; cases err₁
                | error code =>
                  simp only [ea₁] at err₁; cases err₁
                  cases hca : (exprUnvalidatedFail a).1
                  · exact absurd ea₁ (no_arith_when_false h₁ hsub.2.1 hca)
                  · simp
            | _ =>
              have sc := safe_value (expression_sound _ _ (aligned_bindings h₁) c hsub.1) ec₁
              simp [termType] at hty
              have := sc.2; rw [hty.1.1,vp] at this; simp [conforms] at this
          simp only [hmay,↓reduceIte] at trcl
          have eqc := expr_ni_trust_val h₁ h₂ eq hsub.1 trcl veqc ec₁ ec₂
          subst eqc
          cases vc₁ with | mk vty vp =>
          cases vp with
          | bool bv =>
            cases bv
            · cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b <;> simp only [eb₁] at err₁ <;> try cases err₁
              simp only [ih b hb h₁ h₂ eq hsub.2.2 trb (exprVal_if_false veq ec₁ ec₂) eb₁]; rfl
            · cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a <;> simp only [ea₁] at err₁ <;> try cases err₁
              simp only [ih a ha h₁ h₂ eq hsub.2.1 tra (exprVal_if_true veq ec₁ ec₂) ea₁]; rfl
          | _ =>
            have sc := safe_value (expression_sound _ _ (aligned_bindings h₁) c hsub.1) ec₁
            simp [termType] at hty
            have := sc.2; rw [hty.1.1] at this; simp [conforms] at this
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      have trx : (exprUnvalidatedFail x).2 = .trusted := by
        rw [exprUnvalidatedFail.eq_def] at tr
        dsimp only at tr
        cases huf : unaryArithFallible op x.ty.base <;> simp [huf] at tr
        · exact tr
        · exact tr.1
      have veqx := exprVal_un_arg veq
      rw [evalExpr_un] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error code =>
        simp only [ex₁] at err₁; cases err₁
        rw [ih x hx h₁ h₂ eq hsub trx veqx ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error code =>
          rcases eval_error_cases h₂ hsub ex₂ with rfl|rfl
          · rfl
          · have contra := (expr_val_error_iff h₁ h₂ hsub veqx).mpr ex₂
            rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          cases eu : unary op vx₁.payload with
          | ok _ => simp only [eu] at err₁; cases err₁
          | error code =>
            simp only [eu] at err₁; cases err₁
            by_cases huf : unaryArithFallible op x.ty.base = true
            · rw [exprUnvalidatedFail.eq_def] at tr
              simp [huf] at tr
              have eqx := expr_ni_trust_val h₁ h₂ eq hsub tr.2 veqx ex₁ ex₂
              subst eqx; simp only [eu]; rfl
            · by_cases hv : isValidation op = true
              · cases op <;> simp [isValidation] at hv
                all_goals cases vp : vx₁.payload <;> rw [vp] at eu <;> simp [unary] at eu
                all_goals split at eu <;> cases eu
              · have sx := safe_value (expression_sound _ _ (aligned_bindings h₁) x hsub) ex₁
                obtain ⟨_,hok⟩ := unary_non_arith_ok hty sx.2 (Bool.eq_false_iff.mpr huf) (Bool.eq_false_iff.mpr hv)
                rw [hok] at eu; cases eu
    | bucket x w =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      rw [exprUnvalidatedFail.eq_def] at tr
      simp only [maxTrust_trusted_iff] at tr
      have veqx : exprValidations (path ++ [0]) ((fs.map Field.name).zip r₁) x =
          exprValidations (path ++ [0]) ((fs.map Field.name).zip r₂) x := by
        simpa [exprValidations] using veq
      rw [evalExpr_bucket] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error code => simp only [ex₁] at err₁; cases err₁; rw [ih x hx h₁ h₂ eq hsub tr.1 veqx ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error code =>
          rcases eval_error_cases h₂ hsub ex₂ with rfl|rfl
          · rfl
          · have contra := (expr_val_error_iff h₁ h₂ hsub veqx).mpr ex₂
            rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          have eqx := expr_ni_trust_val h₁ h₂ eq hsub tr.2 veqx ex₁ ex₂
          subst eqx; exact err₁
    | round x n =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      rw [exprUnvalidatedFail.eq_def] at tr
      simp only [maxTrust_trusted_iff] at tr
      have veqx : exprValidations (path ++ [0]) ((fs.map Field.name).zip r₁) x =
          exprValidations (path ++ [0]) ((fs.map Field.name).zip r₂) x := by
        simpa [exprValidations] using veq
      rw [evalExpr_round] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error code => simp only [ex₁] at err₁; cases err₁; rw [ih x hx h₁ h₂ eq hsub tr.1 veqx ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error code =>
          rcases eval_error_cases h₂ hsub ex₂ with rfl|rfl
          · rfl
          · have contra := (expr_val_error_iff h₁ h₂ hsub veqx).mpr ex₂
            rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          have eqx := expr_ni_trust_val h₁ h₂ eq hsub tr.2 veqx ex₁ ex₂
          subst eqx; exact err₁
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have trxy : (exprUnvalidatedFail x).2 = .trusted ∧ (exprUnvalidatedFail y).2 = .trusted := by
        rw [exprUnvalidatedFail.eq_def] at tr
        cases op <;> simp [binaryArithFallible] at tr <;> first | exact tr | exact ⟨tr.1,tr.2.1⟩
      have veqx := exprVal_bin_left veq
      rw [evalExpr_bin] at err₁ ⊢
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x with
      | error code => simp only [ex₁] at err₁; cases err₁; rw [ih x hx h₁ h₂ eq hsub.1 trxy.1 veqx ex₁]
      | ok vx₁ =>
        simp only [ex₁] at err₁
        cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x with
        | error code =>
          rcases eval_error_cases h₂ hsub.1 ex₂ with rfl|rfl
          · rfl
          · have contra := (expr_val_error_iff h₁ h₂ hsub.1 veqx).mpr ex₂
            rw [contra] at ex₁; cases ex₁
        | ok vx₂ =>
          split at err₁
          · cases err₁
          · rename_i hns₁
            have hshort_eq : ((op == .and && vx₁.payload == .bool false) || (op == .or && vx₁.payload == .bool true) ||
                (op == .default && vx₁.payload != .none)) =
                ((op == .and && vx₂.payload == .bool false) || (op == .or && vx₂.payload == .bool true) ||
                (op == .default && vx₂.payload != .none)) := by
              by_cases hsc : [Binary.and,.or,.default].contains op = true
              · have hcy : (exprUnvalidatedFail y).1 = true := by
                  cases ey₁ : evalExpr ((fs.map Field.name).zip r₁) y with
                  | error code =>
                    simp only [ey₁] at err₁; cases err₁
                    cases hcy' : (exprUnvalidatedFail y).1
                    · exact absurd ey₁ (no_arith_when_false h₁ hsub.2 hcy')
                    · rfl
                  | ok vy₁ =>
                    simp only [ey₁] at err₁
                    have sx := safe_value (expression_sound _ _ (aligned_bindings h₁) x hsub.1) ex₁
                    have sy := safe_value (expression_sound _ _ (aligned_bindings h₁) y hsub.2) ey₁
                    have hna : binaryArithFallible op = false := by cases op <;> simp [binaryArithFallible] at hsc ⊢
                    obtain ⟨_,hok⟩ := binary_non_arith_ok hty sx.2 sy.2 hna
                    rw [hok] at err₁; cases err₁
                have xtr : x.label.trust = .trusted := by
                  rw [exprUnvalidatedFail.eq_def] at tr
                  cases op <;> simp at hsc <;> simp [binaryArithFallible,hcy] at tr <;> exact tr.2.2
                rw [expr_ni_trust_val h₁ h₂ eq hsub.1 xtr veqx ex₁ ex₂]
              · cases op <;> simp at hsc <;> rfl
            have hns₂ : ¬((op == .and && vx₂.payload == .bool false) || (op == .or && vx₂.payload == .bool true) ||
                (op == .default && vx₂.payload != .none)) = true := by rw [← hshort_eq]; exact hns₁
            simp only [hns₂]
            have veqy := exprVal_bin_right veq ex₁ ex₂ hns₁ hns₂
            cases ey₁ : evalExpr ((fs.map Field.name).zip r₁) y with
            | error code =>
              simp only [ey₁] at err₁; cases err₁
              simp only [ih y hy h₁ h₂ eq hsub.2 trxy.2 veqy ey₁,Bool.false_eq_true,↓reduceIte]
            | ok vy₁ =>
              simp only [ey₁] at err₁
              cases ey₂ : evalExpr ((fs.map Field.name).zip r₂) y with
              | error code =>
                rcases eval_error_cases h₂ hsub.2 ey₂ with rfl|rfl
                · have contra := ih y hy h₂ h₁ eq.symm hsub.2 trxy.2 veqy.symm ey₂
                  rw [contra] at ey₁; cases ey₁
                · have contra := (expr_val_error_iff h₁ h₂ hsub.2 veqy).mpr ey₂
                  rw [contra] at ey₁; cases ey₁
              | ok vy₂ =>
                by_cases haop : binaryArithFallible op = true
                · have xyl : x.label.trust = .trusted ∧ y.label.trust = .trusted := by
                    rw [exprUnvalidatedFail.eq_def] at tr
                    simp [haop] at tr; exact tr.2.2
                  have eqx := expr_ni_trust_val h₁ h₂ eq hsub.1 xyl.1 veqx ex₁ ex₂
                  have eqy := expr_ni_trust_val h₁ h₂ eq hsub.2 xyl.2 veqy ey₁ ey₂
                  subst eqx; subst eqy; exact err₁
                · have sx := safe_value (expression_sound _ _ (aligned_bindings h₁) x hsub.1) ex₁
                  have sy := safe_value (expression_sound _ _ (aligned_bindings h₁) y hsub.2) ey₁
                  obtain ⟨_,hok⟩ := binary_non_arith_ok hty sx.2 sy.2 (Bool.eq_false_iff.mpr haop)
                  rw [hok] at err₁; cases err₁
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      rw [exprUnvalidatedFail.eq_def] at tr
      simp only [maxTrust_trusted_iff] at tr
      obtain ⟨tra,trb,trc⟩ := tr
      have veqa := exprVal_ter_a veq
      rw [evalExpr_ter] at err₁ ⊢
      cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a with
      | error code => simp only [ea₁] at err₁; cases err₁; rw [ih a ha h₁ h₂ eq hsub.1 tra veqa ea₁]
      | ok va₁ =>
        simp only [ea₁] at err₁
        cases ea₂ : evalExpr ((fs.map Field.name).zip r₂) a with
        | error code =>
          rcases eval_error_cases h₂ hsub.1 ea₂ with rfl|rfl
          · rfl
          · have contra := (expr_val_error_iff h₁ h₂ hsub.1 veqa).mpr ea₂
            rw [contra] at ea₁; cases ea₁
        | ok va₂ =>
          have veqb := exprVal_ter_b veq ea₁ ea₂
          cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b with
          | error code => simp only [eb₁] at err₁; cases err₁; simp only [ih b hb h₁ h₂ eq hsub.2.1 trb veqb eb₁]
          | ok vb₁ =>
            simp only [eb₁] at err₁
            cases eb₂ : evalExpr ((fs.map Field.name).zip r₂) b with
            | error code =>
              rcases eval_error_cases h₂ hsub.2.1 eb₂ with rfl|rfl
              · rfl
              · have contra := (expr_val_error_iff h₁ h₂ hsub.2.1 veqb).mpr eb₂
                rw [contra] at eb₁; cases eb₁
            | ok vb₂ =>
              have veqc := exprVal_ter_c veq ea₁ ea₂ eb₁ eb₂
              cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c with
              | error code => simp only [ec₁] at err₁; cases err₁; simp only [ih c hc h₁ h₂ eq hsub.2.2 trc veqc ec₁]
              | ok vc₁ =>
                simp only [ec₁] at err₁
                have sa := safe_value (expression_sound _ _ (aligned_bindings h₁) a hsub.1) ea₁
                have sb := safe_value (expression_sound _ _ (aligned_bindings h₁) b hsub.2.1) eb₁
                have sc := safe_value (expression_sound _ _ (aligned_bindings h₁) c hsub.2.2) ec₁
                obtain ⟨_,hok⟩ := ternary_ok hty sa.2 sb.2 sc.2
                rw [hok] at err₁; cases err₁
    | interpolate s parts =>
      rw [exprUnvalidatedFail.eq_def] at tr
      have allTr : ∀ p ∈ parts, (exprUnvalidatedFail p.1).2 = .trusted := by
        have fold_tr : ∀ (ps : List {p // p ∈ parts}) (init : Bool × Trust),
            (ps.foldl (fun (accC,accT) pair =>
              let (c,t') := exprUnvalidatedFail pair.val.1
              (accC || c,maxTrust accT t')) init).2 = .trusted →
            init.2 = .trusted ∧ ∀ pair ∈ ps, (exprUnvalidatedFail pair.val.1).2 = .trusted := by
          intro ps
          induction ps with
          | nil => intro init h; exact ⟨h,by simp⟩
          | cons hd tl ihp =>
            intro init h
            rw [List.foldl_cons] at h
            obtain ⟨h1,h2⟩ := ihp _ h
            simp only [maxTrust_trusted_iff] at h1
            refine ⟨h1.1,?_⟩
            intro pair mem
            rcases List.mem_cons.mp mem with rfl|ht
            · exact h1.2
            · exact h2 pair ht
        intro p hp
        exact (fold_tr parts.attach (false,.trusted) tr).2 ⟨p,hp⟩ (List.mem_attach _ _)
      rw [evalExpr_interpolate,mapM_interp_attach] at err₁ ⊢
      rw [exprValidations_interp,exprValidations_interp] at veq
      cases hm₁ : parts.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.1).map fun v => display v.payload ++ pair.2) with
      | ok _ => simp only [hm₁] at err₁; cases err₁
      | error code =>
        simp only [hm₁] at err₁; cases err₁
        have step : ∀ (xs : List (Expr × String)) (k : Nat),
            (∀ p ∈ xs, sizeOf p.1 < sizeOf (Expr.e ty l f g (.interpolate s parts)) ∧
              validExpr fs p.1 = true ∧ (exprUnvalidatedFail p.1).2 = .trusted) →
            (interpFold path ((fs.map Field.name).zip r₁) (xs.zipIdx k) (false,[])).2 =
              (interpFold path ((fs.map Field.name).zip r₂) (xs.zipIdx k) (false,[])).2 →
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.1).map fun v => display v.payload ++ pair.2) = .error .arithmetic →
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.1).map fun v => display v.payload ++ pair.2) = .error .arithmetic := by
          intro xs
          induction xs with
          | nil => intro _ _ _ hm'; cases hm'
          | cons hd tl iht =>
            intro k hxs hvf hm'
            rw [List.zipIdx_cons] at hvf
            rw [List.mapM_cons] at hm' ⊢
            obtain ⟨hlt,hv,htr⟩ := hxs hd List.mem_cons_self
            have veqhd : exprValidations (path ++ [k]) ((fs.map Field.name).zip r₁) hd.1 =
                exprValidations (path ++ [k]) ((fs.map Field.name).zip r₂) hd.1 := by
              have hf := congrArg (List.filter fun pair => (path ++ [k]).isPrefixOf pair.1) hvf
              rwa [filter_interpFold_head,filter_interpFold_head] at hf
            cases e₁ : evalExpr ((fs.map Field.name).zip r₁) hd.1 with
            | error c =>
              rw [e₁] at hm'; simp only [Bind.bind,Except.bind,Except.map] at hm'; cases hm'
              rw [ih hd.1 hlt h₁ h₂ eq hv htr veqhd e₁]; rfl
            | ok v₁ =>
              cases t₁ : tl.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.1).map fun v => display v.payload ++ pair.2) with
              | ok _ => rw [e₁,t₁] at hm'; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map] at hm'; cases hm'
              | error c =>
                rw [e₁,t₁] at hm'; simp only [Bind.bind,Except.bind,Except.map] at hm'; cases hm'
                cases e₂ : evalExpr ((fs.map Field.name).zip r₂) hd.1 with
                | error c' =>
                  rcases eval_error_cases h₂ hv e₂ with rfl|rfl
                  · have contra := ih hd.1 hlt h₂ h₁ eq.symm hv htr veqhd.symm e₂
                    rw [contra] at e₁; cases e₁
                  · have contra := (expr_val_error_iff h₁ h₂ hv veqhd).mpr e₂
                    rw [contra] at e₁; cases e₁
                | ok v₂ =>
                  have hvft : (interpFold path ((fs.map Field.name).zip r₁) (tl.zipIdx (k + 1)) (false,[])).2 =
                      (interpFold path ((fs.map Field.name).zip r₂) (tl.zipIdx (k + 1)) (false,[])).2 := by
                    rw [interpFold_cons_ok path _ (hd,k) _ _ e₁,interpFold_cons_ok path _ (hd,k) _ _ e₂,veqhd] at hvf
                    exact List.append_cancel_left hvf
                  rw [iht (k + 1) (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) hvft t₁]; rfl
        rw [step parts 0 (fun p hp => ⟨by have := List.sizeOf_lt_of_mem hp; cases p; simp at this ⊢; omega,hsub p hp,allTr p hp⟩) veq hm₁]; rfl

theorem expr_ni_trust {fs r₁ r₂ e path}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (eq : projRow trustLevel fs r₁ = projRow trustLevel fs r₂)
    (valid : validExpr fs e = true)
    (veq : exprValidations path ((fs.map Field.name).zip r₁) e =
      exprValidations path ((fs.map Field.name).zip r₂) e) :
    (e.label.trust = .trusted → ∀ v₁ v₂,
      evalExpr ((fs.map Field.name).zip r₁) e = .ok v₁ →
      evalExpr ((fs.map Field.name).zip r₂) e = .ok v₂ → v₁ = v₂) ∧
    ((exprUnvalidatedFail e).2 = .trusted → ∀ code,
      evalExpr ((fs.map Field.name).zip r₁) e = .error code ↔
      evalExpr ((fs.map Field.name).zip r₂) e = .error code) := by
  refine ⟨fun tr _ _ ev₁ ev₂ => expr_ni_trust_val h₁ h₂ eq valid tr veq ev₁ ev₂,fun tr code => ?_⟩
  constructor
  · intro e₁
    rcases eval_error_cases h₁ valid e₁ with rfl|rfl
    · exact expr_ni_trust_arith h₁ h₂ eq valid tr veq e₁
    · exact (expr_val_error_iff h₁ h₂ valid veq).mp e₁
  · intro e₂
    rcases eval_error_cases h₂ valid e₂ with rfl|rfl
    · exact expr_ni_trust_arith h₂ h₁ eq.symm valid tr veq.symm e₂
    · exact (expr_val_error_iff h₁ h₂ valid veq).mpr e₂

theorem unvalidated_fail_le_failure {fs : List Field} {e : Expr}
    (hv : validExpr fs e = true) (hf : e.failure.trust = .trusted) :
    (exprUnvalidatedFail e).2 = .trusted := by
  have trust_join_eq : ∀ a b : Label,
      (a.join b).trust = .trusted ↔ a.trust = .trusted ∧ b.trust = .trusted := by
    intro a b; simp [Label.join]
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨_,hann,hsub⟩ := validExpr_parts hv
    dsimp only [Expr.failure] at hf
    rw [exprUnvalidatedFail.eq_def]
    cases term with
    | lit _ | field _ => rfl
    | «if» c a b =>
      have hc_lt : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha_lt : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb_lt : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,hfeq,_⟩ := hann
      rw [← hfeq] at hf
      simp only [trust_join_eq,trust_bottom] at hf
      have hc : (exprUnvalidatedFail c).2 = .trusted := ih c hc_lt hsub.1 hf.1.1.1.2
      have ha : (exprUnvalidatedFail a).2 = .trusted := ih a ha_lt hsub.2.1 hf.1.1.2
      have hb : (exprUnvalidatedFail b).2 = .trusted := ih b hb_lt hsub.2.2 hf.1.2
      dsimp only; rw [hc,ha,hb]
      split <;> simp [hf.2,maxTrust]
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,hfeq,_⟩ := hann
      rw [← hfeq] at hf
      dsimp only
      by_cases huf : unaryArithFallible op x.ty.base = true
      · simp only [huf,or_true,↓reduceIte,trust_join_eq,trust_bottom] at hf ⊢
        rw [ih x hx hsub hf.1.2,hf.2.2]; rfl
      · have huff : unaryArithFallible op x.ty.base = false := Bool.eq_false_iff.mpr huf
        simp only [huff,Bool.false_eq_true,↓reduceIte] at hf ⊢
        split at hf <;> simp only [trust_join_eq,trust_bottom] at hf
        · exact ih x hx hsub hf.1.2
        · exact ih x hx hsub hf.2
    | bucket x w =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,hfeq,_⟩ := hann
      rw [← hfeq] at hf
      simp only [trust_join_eq,trust_bottom] at hf
      dsimp only; rw [ih x hx hsub hf.1.2,hf.2.2]; rfl
    | round x n =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,hfeq,_⟩ := hann
      rw [← hfeq] at hf
      simp only [trust_join_eq,trust_bottom] at hf
      dsimp only; rw [ih x hx hsub hf.1.2,hf.2.2]; rfl
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      cases op with
      | add | sub | mul | div | mod =>
        simp [annotations,exprChildren,binaryArithFallible] at hann
        obtain ⟨_,hfeq,_⟩ := hann
        rw [← hfeq] at hf
        simp only [trust_join_eq,trust_bottom] at hf
        have htx := ih x hx hsub.1 hf.1.1.2
        have hty := ih y hy hsub.2 hf.1.2
        simp [binaryArithFallible,htx,hty,hf.2.1.2,hf.2.2,maxTrust]
      | and | or | default =>
        simp [annotations,exprChildren] at hann
        obtain ⟨_,hfeq,_⟩ := hann
        rw [← hfeq] at hf
        simp only [trust_join_eq,trust_bottom] at hf
        have htx := ih x hx hsub.1 hf.1.1.2
        have hty := ih y hy hsub.2 hf.1.2
        dsimp only
        split
        · exfalso; rename_i hbad; revert hbad; decide
        · split
          · simp only [htx,hty]; split <;> simp [hf.2,maxTrust]
          · simp [htx,hty,maxTrust]
      | _ =>
        simp [annotations,exprChildren,binaryArithFallible] at hann
        obtain ⟨_,hfeq,_⟩ := hann
        rw [← hfeq] at hf
        simp only [trust_join_eq,trust_bottom] at hf
        have htx := ih x hx hsub.1 hf.1.2
        have hty := ih y hy hsub.2 hf.2
        simp [binaryArithFallible,htx,hty,maxTrust]
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨_,hfeq,_⟩ := hann
      rw [← hfeq] at hf
      simp only [trust_join_eq,trust_bottom] at hf
      have hta := ih a ha hsub.1 hf.1.1.2
      have htb := ih b hb hsub.2.1 hf.1.2
      have htc := ih c hc hsub.2.2 hf.2
      simp [hta,htb,htc,maxTrust]
    | interpolate s parts =>
      simp [annotations,exprChildren] at hann
      obtain ⟨_,hfeq,_⟩ := hann
      rw [← hfeq] at hf
      have hall_f : ∀ pair ∈ parts, pair.1.failure.trust = .trusted := by
        have fold_tr : ∀ (es : List Expr) (acc : Label),
            (es.foldl (fun a x => a.join x.failure) acc).trust = .trusted →
            acc.trust = .trusted ∧ ∀ x ∈ es, x.failure.trust = .trusted := by
          intro es
          induction es with
          | nil => intro acc h; exact ⟨h,fun _ hc => by cases hc⟩
          | cons u us ihf =>
            intro acc h
            simp only [List.foldl_cons] at h
            obtain ⟨h1,h2⟩ := ihf _ h
            rw [trust_join_eq] at h1
            exact ⟨h1.1,fun x hx => by rcases List.mem_cons.mp hx with rfl|ht; exact h1.2; exact h2 x ht⟩
        intro pair hp
        exact (fold_tr (parts.map Prod.fst) bottom hf).2 pair.1 (List.mem_map.mpr ⟨pair,hp,rfl⟩)
      have fold_ok : ∀ (ps : List {x // x ∈ parts}) (init : Bool × Trust),
          init.2 = .trusted →
          (ps.foldl (fun (accC,accT) pair =>
            let (c,tr) := exprUnvalidatedFail pair.val.1
            (accC || c,maxTrust accT tr)) init).2 = .trusted := by
        intro ps
        induction ps with
        | nil => intro init hi; exact hi
        | cons hd tl ihp =>
          intro init hi
          simp only [List.foldl_cons]
          apply ihp
          rcases hd with ⟨⟨ex,st⟩,hmem⟩
          have hlt : sizeOf ex < sizeOf (Expr.e ty l f g (.interpolate s parts)) := by
            have := List.sizeOf_lt_of_mem hmem
            simp at this ⊢; omega
          have htr := ih ex hlt (hsub (ex,st) hmem) (hall_f (ex,st) hmem)
          simp [hi,htr,maxTrust]
      exact fold_ok parts.attach (false,.trusted) rfl

end DanaCore
