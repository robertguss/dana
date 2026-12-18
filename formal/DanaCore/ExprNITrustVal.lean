import DanaCore.ExprValTrace

namespace DanaCore

theorem expr_ni_trust_val {fs r₁ r₂ e path v₁ v₂}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (eq : projRow trustLevel fs r₁ = projRow trustLevel fs r₂)
    (valid : validExpr fs e = true) (tr : e.label.trust = .trusted)
    (veq : exprValidations path ((fs.map Field.name).zip r₁) e =
      exprValidations path ((fs.map Field.name).zip r₂) e)
    (ev₁ : evalExpr ((fs.map Field.name).zip r₁) e = .ok v₁)
    (ev₂ : evalExpr ((fs.map Field.name).zip r₂) e = .ok v₂) : v₁ = v₂ := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) generalizing path v₁ v₂ with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    obtain ⟨hty,hann,hsub⟩ := validExpr_parts valid
    dsimp only [Expr.label] at tr
    cases term with
    | lit v => rw [evalExpr_lit] at ev₁ ev₂; cases ev₁; cases ev₂; rfl
    | field n =>
      simp [termType] at hty
      cases hf : fs.find? (·.name == n) with
      | none => simp [hf] at hty
      | some fld =>
        simp [annotations,hf] at hann
        obtain ⟨rfl,_,_⟩ := hann
        have lk := projRow_lookup trustLevel h₁.1 h₂.1 eq hf (by simp [trustLevel,tr])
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
      simp only [trust_join,trust_bottom,maxTrust_trusted_iff] at tr
      rw [evalExpr_if] at ev₁ ev₂
      cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c <;> simp only [ec₁] at ev₁ <;> try cases ev₁
      cases ec₂ : evalExpr ((fs.map Field.name).zip r₂) c <;> simp only [ec₂] at ev₂ <;> try cases ev₂
      rename_i vc₁ vc₂
      have eqc := ih c hc hsub.1 tr.1.1.2 (exprVal_if_cond veq) ec₁ ec₂
      subst eqc
      cases vc₁ with | mk vty vp =>
      cases vp with
      | bool bv =>
        cases bv
        · cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b <;> simp only [eb₁] at ev₁ <;> try cases ev₁
          cases eb₂ : evalExpr ((fs.map Field.name).zip r₂) b <;> simp only [eb₂] at ev₂ <;> try cases ev₂
          have eqb := ih b hb hsub.2.2 tr.2 (exprVal_if_false veq ec₁ ec₂) eb₁ eb₂
          subst eqb; rfl
        · cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a <;> simp only [ea₁] at ev₁ <;> try cases ev₁
          cases ea₂ : evalExpr ((fs.map Field.name).zip r₂) a <;> simp only [ea₂] at ev₂ <;> try cases ev₂
          have eqa := ih a ha hsub.2.1 tr.1.2 (exprVal_if_true veq ec₁ ec₂) ea₁ ea₂
          subst eqa; rfl
      | _ => cases ev₁
    | un op x =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      rw [evalExpr_un] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      rename_i vx₁ vx₂
      by_cases hv : isValidation op = true
      · cases hnull : ty.nullable with
        | false =>
          have sx₁ := safe_value (expression_sound _ _ (aligned_bindings h₁) x hsub) ex₁
          have sx₂ := safe_value (expression_sound _ _ (aligned_bindings h₂) x hsub) ex₂
          have hxty : x.ty = ⟨.text,false⟩ := by
            cases op <;> simp [isValidation] at hv
            all_goals cases hb : x.ty.base <;> simp [termType,unaryType,hb] at hty
            all_goals first | rw [hty] at hb ⊢ | (obtain ⟨_,heq⟩ := hty; rw [heq] at hb ⊢)
            all_goals cases ty with | mk b n => simp at hb hnull ⊢; exact ⟨hb,hnull⟩
          cases vp₁ : vx₁.payload <;> (have c₁ := sx₁.2; rw [hxty,vp₁] at c₁; simp [conforms] at c₁)
          cases vp₂ : vx₂.payload <;> (have c₂ := sx₂.2; rw [hxty,vp₂] at c₂; simp [conforms] at c₂)
          rename_i s₁ s₂
          cases eu₁ : unary op (.text s₁) <;> simp only [vp₁,eu₁] at ev₁ <;> try cases ev₁
          cases eu₂ : unary op (.text s₂) <;> simp only [vp₂,eu₂] at ev₂ <;> try cases ev₂
          have hs₁ : unary op (.text s₁) = .ok (.text s₁) := by
            cases op <;> simp [isValidation] at hv
            all_goals simp only [unary] at eu₁ ⊢
            all_goals split at eu₁ <;> try cases eu₁
            all_goals rename_i hok; simp [hok]
          have hs₂ : unary op (.text s₂) = .ok (.text s₂) := by
            cases op <;> simp [isValidation] at hv
            all_goals simp only [unary] at eu₂ ⊢
            all_goals split at eu₂ <;> try cases eu₂
            all_goals rename_i hok; simp [hok]
          have hf := congrArg (List.filter fun pair => pair.1 == path) veq
          rw [exprValidations,exprValidations] at hf
          simp only [hv,↓reduceIte,ex₁,ex₂,vp₁,vp₂,hs₁,hs₂,List.filter_append,
            filter_exact_child (exprValidations_prefix _ _ _),List.nil_append,List.filter_cons,
            beq_self_eq_true,List.filter_nil,List.cons.injEq,Prod.mk.injEq,Except.ok.injEq,Payload.text.injEq] at hf
          have eqs : s₁ = s₂ := hf.1.2
          subst eqs; rw [hs₁] at eu₁; rw [hs₂] at eu₂; cases eu₁; cases eu₂; rfl
        | true =>
          have hntp : isTryParse op = false := by cases op <;> simp [isValidation,isTryParse] at hv ⊢
          simp [annotations,exprChildren,hv,hnull,hntp] at hann
          obtain ⟨rfl,_,_⟩ := hann
          have xtr : x.label.trust = .trusted := by simpa using tr
          have eqx := ih x hx hsub xtr (exprVal_un_arg veq) ex₁ ex₂
          subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
      · have hnv : isValidation op = false := Bool.eq_false_iff.mpr hv
        by_cases htp : isTryParse op = true
        · cases hnull : x.ty.nullable with
          | false =>
            cases eu₁ : unary op vx₁.payload with
            | error _ => simp only [eu₁] at ev₁; cases ev₁
            | ok p₁ =>
              cases eu₂ : unary op vx₂.payload with
              | error _ => simp only [eu₂] at ev₂; cases ev₂
              | ok p₂ =>
                simp only [eu₁,Except.map] at ev₁; cases ev₁
                simp only [eu₂,Except.map] at ev₂; cases ev₂
                have hf := congrArg (List.filter fun pair => pair.1 == path) veq
                rw [exprValidations,exprValidations] at hf
                simp only [hnv,Bool.false_eq_true,↓reduceIte,htp,hnull,Bool.not_false,Bool.and_true,
                  ex₁,ex₂,eu₁,eu₂,List.filter_append,filter_exact_child (exprValidations_prefix _ _ _),
                  List.nil_append,List.filter_cons,beq_self_eq_true,List.filter_nil,List.cons.injEq,
                  Prod.mk.injEq,Except.ok.injEq] at hf
                rw [hf.1.2]
          | true =>
            simp [annotations,exprChildren,hnv,hnull] at hann
            obtain ⟨rfl,_,_⟩ := hann
            have xtr : x.label.trust = .trusted := by simpa using tr
            have eqx := ih x hx hsub xtr (exprVal_un_arg veq) ex₁ ex₂
            subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
        · have hntp : isTryParse op = false := Bool.eq_false_iff.mpr htp
          simp [annotations,exprChildren,hnv,hntp] at hann
          obtain ⟨rfl,_,_⟩ := hann
          have xtr : x.label.trust = .trusted := by simpa using tr
          have eqx := ih x hx hsub xtr (exprVal_un_arg veq) ex₁ ex₂
          subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
    | bucket x w =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨rfl,_,_⟩ := hann
      have xtr : x.label.trust = .trusted := by simpa using tr
      have veqx : exprValidations (path ++ [0]) ((fs.map Field.name).zip r₁) x =
          exprValidations (path ++ [0]) ((fs.map Field.name).zip r₂) x := by
        simpa [exprValidations] using veq
      rw [evalExpr_bucket] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      have eqx := ih x hx hsub xtr veqx ex₁ ex₂
      subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
    | round x n =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨rfl,_,_⟩ := hann
      have xtr : x.label.trust = .trusted := by simpa using tr
      have veqx : exprValidations (path ++ [0]) ((fs.map Field.name).zip r₁) x =
          exprValidations (path ++ [0]) ((fs.map Field.name).zip r₂) x := by
        simpa [exprValidations] using veq
      rw [evalExpr_round] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      have eqx := ih x hx hsub xtr veqx ex₁ ex₂
      subst eqx; rw [ev₁] at ev₂; cases ev₂; rfl
    | bin op x y =>
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have xytr : x.label.trust = .trusted ∧ y.label.trust = .trusted := by
        cases op <;> simp [annotations,exprChildren,binaryArithFallible] at hann
        all_goals
          obtain ⟨rfl,_,_⟩ := hann
          simpa using tr
      rw [evalExpr_bin] at ev₁ ev₂
      cases ex₁ : evalExpr ((fs.map Field.name).zip r₁) x <;> simp only [ex₁] at ev₁ <;> try cases ev₁
      cases ex₂ : evalExpr ((fs.map Field.name).zip r₂) x <;> simp only [ex₂] at ev₂ <;> try cases ev₂
      rename_i vx₁ vx₂
      have eqx := ih x hx hsub.1 xytr.1 (exprVal_bin_left veq) ex₁ ex₂
      subst eqx
      split at ev₁
      · rename_i hs; simp only [hs,↓reduceIte] at ev₂; rw [ev₁] at ev₂; cases ev₂; rfl
      · rename_i hns; simp only [hns] at ev₂
        cases ey₁ : evalExpr ((fs.map Field.name).zip r₁) y <;> simp only [ey₁] at ev₁ <;> try cases ev₁
        cases ey₂ : evalExpr ((fs.map Field.name).zip r₂) y <;> simp only [ey₂] at ev₂ <;> try cases ev₂
        have eqy := ih y hy hsub.2 xytr.2 (exprVal_bin_right veq ex₁ ex₂ hns hns) ey₁ ey₂
        subst eqy; rw [ev₁] at ev₂; cases ev₂; rfl
    | ter op a b c =>
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      simp [annotations,exprChildren] at hann
      obtain ⟨rfl,_,_⟩ := hann
      simp only [trust_join,trust_bottom,maxTrust_trusted_iff] at tr
      rw [evalExpr_ter] at ev₁ ev₂
      cases ea₁ : evalExpr ((fs.map Field.name).zip r₁) a <;> simp only [ea₁] at ev₁ <;> try cases ev₁
      cases ea₂ : evalExpr ((fs.map Field.name).zip r₂) a <;> simp only [ea₂] at ev₂ <;> try cases ev₂
      have eqa := ih a ha hsub.1 tr.1.1.2 (exprVal_ter_a veq) ea₁ ea₂
      subst eqa
      cases eb₁ : evalExpr ((fs.map Field.name).zip r₁) b <;> simp only [eb₁] at ev₁ <;> try cases ev₁
      cases eb₂ : evalExpr ((fs.map Field.name).zip r₂) b <;> simp only [eb₂] at ev₂ <;> try cases ev₂
      have eqb := ih b hb hsub.2.1 tr.1.2 (exprVal_ter_b veq ea₁ ea₂) eb₁ eb₂
      subst eqb
      cases ec₁ : evalExpr ((fs.map Field.name).zip r₁) c <;> simp only [ec₁] at ev₁ <;> try cases ev₁
      cases ec₂ : evalExpr ((fs.map Field.name).zip r₂) c <;> simp only [ec₂] at ev₂ <;> try cases ev₂
      have eqc := ih c hc hsub.2.2 tr.2 (exprVal_ter_c veq ea₁ ea₂ eb₁ eb₂) ec₁ ec₂
      subst eqc; rw [ev₁] at ev₂; cases ev₂; rfl
    | interpolate s parts =>
      have hsub' := hsub
      simp [annotations,exprChildren] at hann
      obtain ⟨hl,_,_⟩ := hann
      rw [← hl] at tr
      have allTr : ∀ p ∈ parts, p.1.label.trust = .trusted := by
        have hkeep := (foldl_join_keep trustLevel (parts.map Prod.fst) Expr.label bottom).mp (by simp [trustLevel,tr])
        intro p hp
        simpa [trustLevel] using hkeep.2 p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
      rw [evalExpr_interpolate,mapM_interp_attach] at ev₁ ev₂
      rw [exprValidations_interp,exprValidations_interp] at veq
      cases hm₁ : parts.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.1).map fun v => display v.payload ++ pair.2) <;>
        simp only [hm₁] at ev₁ <;> try cases ev₁
      cases hm₂ : parts.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.1).map fun v => display v.payload ++ pair.2) <;>
        simp only [hm₂] at ev₂ <;> try cases ev₂
      rename_i ps₁ ps₂
      have eqps : ps₁ = ps₂ := by
        have step : ∀ (xs : List (Expr × String)) (k : Nat) {a b},
            (∀ p ∈ xs, sizeOf p.1 < sizeOf (Expr.e ty l f g (.interpolate s parts)) ∧
              validExpr fs p.1 = true ∧ p.1.label.trust = .trusted) →
            (interpFold path ((fs.map Field.name).zip r₁) (xs.zipIdx k) (false,[])).2 =
              (interpFold path ((fs.map Field.name).zip r₂) (xs.zipIdx k) (false,[])).2 →
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.1).map fun v => display v.payload ++ pair.2) = .ok a →
            xs.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.1).map fun v => display v.payload ++ pair.2) = .ok b →
            a = b := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _ _ ha hb; cases ha; cases hb; rfl
          | cons hd tl iht =>
            intro k a b hxs hvf ha hb
            rw [List.zipIdx_cons] at hvf
            rw [List.mapM_cons] at ha hb
            cases e₁ : evalExpr ((fs.map Field.name).zip r₁) hd.1 <;>
              cases t₁ : tl.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₁) pair.1).map fun v => display v.payload ++ pair.2) <;>
              (rw [e₁,t₁] at ha; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map] at ha; try cases ha)
            cases e₂ : evalExpr ((fs.map Field.name).zip r₂) hd.1 <;>
              cases t₂ : tl.mapM (fun pair => (evalExpr ((fs.map Field.name).zip r₂) pair.1).map fun v => display v.payload ++ pair.2) <;>
              (rw [e₂,t₂] at hb; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map] at hb; try cases hb)
            obtain ⟨hlt,hv,htr⟩ := hxs hd List.mem_cons_self
            have veqhd : exprValidations (path ++ [k]) ((fs.map Field.name).zip r₁) hd.1 =
                exprValidations (path ++ [k]) ((fs.map Field.name).zip r₂) hd.1 := by
              have hf := congrArg (List.filter fun pair => (path ++ [k]).isPrefixOf pair.1) hvf
              rwa [filter_interpFold_head,filter_interpFold_head] at hf
            have eqhd := ih hd.1 hlt hv htr veqhd e₁ e₂
            subst eqhd
            have hvft : (interpFold path ((fs.map Field.name).zip r₁) (tl.zipIdx (k + 1)) (false,[])).2 =
                (interpFold path ((fs.map Field.name).zip r₂) (tl.zipIdx (k + 1)) (false,[])).2 := by
              rw [interpFold_cons_ok path _ (hd,k) _ _ e₁,interpFold_cons_ok path _ (hd,k) _ _ e₂,veqhd] at hvf
              exact List.append_cancel_left hvf
            rw [iht (k + 1) (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) hvft t₁ t₂]
        exact step parts 0 (fun p hp => ⟨by have := List.sizeOf_lt_of_mem hp; cases p; simp at this ⊢; omega,hsub' p hp,allTr p hp⟩) veq hm₁ hm₂
      subst eqps; rfl

end DanaCore
