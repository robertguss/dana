import DanaCore.IntegrityControlHelpers

namespace DanaCore

theorem arg_col_eq {α : Type} {t : TableTy} {ops : List α} {arg : α → Option Expr}
    {r₁ r₂ : Rows} {args₁ args₂ : List (List Payload)} {k m : Nat}
    (hk1 : k < r₁.length) (hk2 : k < r₂.length) (hm : m < ops.length)
    (ht₁ : typedBag t r₁) (ht₂ : typedBag t r₂)
    (hp : projRow trustLevel t.fields (r₁[k]'hk1) = projRow trustLevel t.fields (r₂[k]'hk2))
    (hotr : r₁.map (rowExprTrace t.names (ops.filterMap arg)) = r₂.map (rowExprTrace t.names (ops.filterMap arg)))
    (hval : ∀ e, arg (ops[m]'hm) = some e → validExpr t.fields e = true ∧ e.label.trust = .trusted)
    (ha₁ : r₁.mapM (arguments t.names arg ops) = .ok args₁)
    (ha₂ : r₂.mapM (arguments t.names arg ops) = .ok args₂) :
    (args₁[k]'(by rw [mapM_length ha₁]; exact hk1))[m]? =
      (args₂[k]'(by rw [mapM_length ha₂]; exact hk2))[m]? := by
  have harg1 := mapM_getElem_eq ha₁ k hk1
  have harg2 := mapM_getElem_eq ha₂ k hk2
  have hm1 := mapM_getElem_eq harg1 m hm
  have hm2 := mapM_getElem_eq harg2 m hm
  rw [List.getElem?_eq_getElem (by rw [mapM_length harg1]; exact hm),
    List.getElem?_eq_getElem (by rw [mapM_length harg2]; exact hm)]
  congr 1
  unfold argument at hm1 hm2
  cases hargm : arg (ops[m]'hm) with
  | none =>
    rw [hargm] at hm1 hm2
    exact (Except.ok.inj hm1).symm.trans (Except.ok.inj hm2)
  | some e =>
    rw [hargm] at hm1 hm2; dsimp only at hm1 hm2
    cases ev1 : evalExpr (t.names.zip (r₁[k]'hk1)) e with
    | error _ => rw [ev1] at hm1; cases hm1
    | ok v₁ =>
      rw [ev1] at hm1
      cases ev2 : evalExpr (t.names.zip (r₂[k]'hk2)) e with
      | error _ => rw [ev2] at hm2; cases hm2
      | ok v₂ =>
        rw [ev2] at hm2
        have hrow_tr : rowExprTrace t.names (ops.filterMap arg) (r₁[k]'hk1) =
            rowExprTrace t.names (ops.filterMap arg) (r₂[k]'hk2) := by
          have := congrArg (·[k]?) hotr; simp [hk1,hk2] at this; exact this
        obtain ⟨idx,hidx,hget_e⟩ := List.mem_iff_getElem.mp
          (List.mem_filterMap.mpr ⟨ops[m]'hm,List.getElem_mem hm,hargm⟩)
        have htr_e : exprValidations [] (t.names.zip (r₁[k]'hk1)) e =
            exprValidations [] (t.names.zip (r₂[k]'hk2)) e := by
          have := congrArg (·[idx]?) hrow_tr
          simp [rowExprTrace,hidx,hget_e] at this; exact this
        obtain ⟨hve,htre⟩ := hval e hargm
        have hveq := (expr_ni_trust (ht₁.2 _ (List.getElem_mem hk1)) (ht₂.2 _ (List.getElem_mem hk2))
          hp hve htr_e).1 htre v₁ v₂ ev1 ev2
        exact (Except.ok.inj hm1).symm.trans ((congrArg Value.payload hveq).trans (Except.ok.inj hm2))

theorem arguments_eq_mapM {α : Type} (names : List String) (arg : α → Option Expr)
    (ops : List α) (rows : Rows) :
    rows.mapM (arguments names arg ops) =
    rows.mapM (fun r => (ops.mapM (fun x => match arg x with
      | none => Except.ok (Payload.bool true)
      | some e => (evalExpr (names.zip r) e).map (fun (v : Value) => v.payload))).map (fun ys => ys)) := by
  congr 1; funext r
  have h1 : arguments names arg ops r = ops.mapM (fun x => match arg x with
      | none => Except.ok (Payload.bool true)
      | some e => (evalExpr (names.zip r) e).map (fun (v : Value) => v.payload)) := by
    unfold arguments; congr 1
  rw [h1]
  cases ops.mapM (fun x => match arg x with
    | none => Except.ok (Payload.bool true)
    | some e => (evalExpr (names.zip r) e).map (fun (v : Value) => v.payload)) with
  | error _ => rfl
  | ok _ => rfl

theorem summarize_err_iff {p : Program} {qty : TableTy} {j : Nat} {ns : List String}
    {aggs : List NamedAgg} {prev : Plan} {bags₁ bags₂ : Array Rows} {r₁ r₂ : Rows}
    (hpj : p.plans[j]? = some prev) (hb₁ : bags₁[j]? = some r₁) (hb₂ : bags₂[j]? = some r₂)
    (ht₁ : typedBag prev.ty r₁) (ht₂ : typedBag prev.ty r₂)
    (hva : ∀ x ∈ aggs, ∀ e, x.2.arg = some e → validExpr prev.ty.fields e = true)
    (hct : ∀ x ∈ aggs, (match x.2 with
      | .min e | .max e => (!(exprUnvalidatedFail e).1 || (prev.ty.axes.trust == .trusted && (exprUnvalidatedFail e).2 == .trusted))
      | _ => prev.ty.axes.trust == .trusted && labelTrusted (prev.ty.labels ns) &&
          x.2.arg.all (fun e => e.label.trust == .trusted && (exprUnvalidatedFail e).2 == .trusted)) = true)
    (hprev : projTable trustLevel prev.ty r₁ r₂)
    (hval_tr : planValTrace p ⟨qty,.summarize j ns aggs⟩ bags₁ = planValTrace p ⟨qty,.summarize j ns aggs⟩ bags₂) :
    ∀ code, summarize prev.ty ns aggs r₁ = .error code ↔ summarize prev.ty ns aggs r₂ = .error code := by
  intro code
  unfold summarize
  by_cases hmm : ∀ x ∈ aggs, match x.2 with | .min _ | .max _ => true | _ => false
  · have harg_iff : ∀ c, r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) = .error c ↔
        r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) = .error c := by
      rw [arguments_eq_mapM,arguments_eq_mapM]
      by_cases hany : ∃ x ∈ aggs, ∃ e, x.2.arg = some e ∧ (exprUnvalidatedFail e).1 = true
      · obtain ⟨x0,hx0,e0,he0,hc0⟩ := hany
        have hax : prev.ty.axes.trust = .trusted := by
          have := hct x0 hx0; have hm0 := hmm x0 hx0
          cases ha0 : x0.2 <;> simp [ha0,Agg.arg] at hm0 he0 this
          all_goals subst he0; simp [hc0] at this; exact this.1
        obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
        have hpr := hprev (by simp [trustLevel,hm])
        simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
        have hotr := planValTrace_ordered_eq (q := ⟨qty,.summarize j ns aggs⟩) rfl hpj hb₁ hb₂ hax hval_tr
        exact mapM_rows_ordered_err_iff (mk := fun _ p => p) (fin := fun _ ys => ys) ht₁.2 ht₂.2 hpr
          (fun x hx e he => by
            refine ⟨hva x hx e he,?_⟩
            have := hct x hx; have hmx := hmm x hx
            cases hax' : x.2 <;> simp [hax',Agg.arg] at hmx he this
            all_goals rw [he] at this; cases hce : (exprUnvalidatedFail e).1 <;> simp_all)
          hotr
      · have hall_f : ∀ x ∈ aggs, ∀ e, x.2.arg = some e → validExpr prev.ty.fields e = true ∧ (exprUnvalidatedFail e).1 = false := by
          intro x hx e he; refine ⟨hva x hx e he,?_⟩
          cases hce : (exprUnvalidatedFail e).1 with
          | false => rfl
          | true => exact absurd ⟨x,hx,e,he,hce⟩ hany
        intro c
        have hve := planValTrace_hasValErr (q := ⟨qty,.summarize j ns aggs⟩) rfl hpj hb₁ hb₂ hval_tr
        have hmid : (c = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) (aggs.filterMap fun x => x.2.arg) r₁ = true) ↔
            (c = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) (aggs.filterMap fun x => x.2.arg) r₂ = true) := by
          simpa [TableTy.names,opExprs] using congrArg (fun b => c = .validation ∧ b = true) hve
        exact (mapM_rows_valOnly_err (mk := fun _ p => p) (fin := fun _ ys => ys) ht₁.2 hall_f c).trans
          (hmid.trans (mapM_rows_valOnly_err (mk := fun _ p => p) (fin := fun _ ys => ys) ht₂.2 hall_f c).symm)
    cases ha₁ : r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) with
    | error c => rw [(harg_iff c).mp ha₁]; simp [bind,Except.bind]
    | ok args₁ =>
      cases ha₂ : r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) with
      | error c => have := (harg_iff c).mpr ha₂; rw [ha₁] at this; cases this
      | ok args₂ =>
        obtain ⟨o₁,ho₁⟩ := summarize_allMinMax_ok (t := prev.ty) (ns := ns) (rows := r₁) (args := args₁) hmm
        obtain ⟨o₂,ho₂⟩ := summarize_allMinMax_ok (t := prev.ty) (ns := ns) (rows := r₂) (args := args₂) hmm
        simp only [bind,Except.bind] at ho₁ ho₂ ⊢
        rw [ho₁,ho₂]; simp
  · have hex : ∃ x ∈ aggs, (match x.2 with | .min _ | .max _ => false | _ => true) = true :=
      Classical.byContradiction fun h => hmm fun x hx => by
        cases hxa : x.2
        all_goals try rfl
        all_goals exact absurd ⟨x,hx,by simp [hxa]⟩ h
    obtain ⟨x0,hx0,hnmm⟩ := hex
    have hct0 := hct x0 hx0
    have ⟨hax,hns_tr⟩ : prev.ty.axes.trust = .trusted ∧ labelTrusted (prev.ty.labels ns) = true := by
      cases hxa : x0.2 <;> simp [hxa] at hnmm hct0
      all_goals exact ⟨hct0.1.1,hct0.1.2⟩
    obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
    have hpr := hprev (by simp [trustLevel,hm])
    simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
    have hotr := planValTrace_ordered_eq (q := ⟨qty,.summarize j ns aggs⟩) rfl hpj hb₁ hb₂ hax hval_tr
    have harg_iff : ∀ c, r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) = .error c ↔
        r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) = .error c := by
      rw [arguments_eq_mapM,arguments_eq_mapM]
      exact mapM_rows_ordered_err_iff (mk := fun _ p => p) (fin := fun _ ys => ys) ht₁.2 ht₂.2 hpr
        (fun x hx e he => by
          refine ⟨hva x hx e he,?_⟩
          have hcx := hct x hx
          cases hxa : x.2 <;> simp [hxa,Agg.arg] at he hcx
          · rw [he] at hcx; cases hce : (exprUnvalidatedFail e).1 <;> simp_all
          · rw [he] at hcx; cases hce : (exprUnvalidatedFail e).1 <;> simp_all
          all_goals rw [he] at hcx; simp [hcx.2.2])
        hotr
    cases ha₁ : r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) with
    | error c => rw [(harg_iff c).mp ha₁]; simp [bind,Except.bind]
    | ok args₁ =>
      cases ha₂ : r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) aggs) with
      | error c => have := (harg_iff c).mpr ha₂; rw [ha₁] at this; cases this
      | ok args₂ =>
        have hlen : r₁.length = r₂.length := by have := congrArg List.length hpr; simpa using this
        have hpk : ∀ k (h1 : k < r₁.length) (h2 : k < r₂.length),
            projRow trustLevel prev.ty.fields (r₁[k]'h1) = projRow trustLevel prev.ty.fields (r₂[k]'h2) := by
          intro k h1 h2; have := congrArg (·[k]?) hpr; simp [h1,h2] at this; exact this
        have hkey_eq : r₁.map (project prev.ty.names ns) = r₂.map (project prev.ty.names ns) := by
          apply List.ext_getElem (by simpa using hlen)
          intro k h1 h2; simp only [List.getElem_map]
          exact project_trusted_eq (ht₁.2 _ (List.getElem_mem (by simpa using h1)))
            (ht₂.2 _ (List.getElem_mem (by simpa using h2))) hns_tr (hpk k _ _)
        have hgk : groupKeys prev.ty.names ns r₁ = groupKeys prev.ty.names ns r₂ := by
          unfold groupKeys; rw [hkey_eq]
        have hpart_len : (partitions prev.ty.names ns r₁).length = (partitions prev.ty.names ns r₂).length := by
          simp [partitions,hgk]
        simp only [bind,Except.bind]
        apply list_mapM_err_iff hpart_len
        intro pi hp1 hp2 c
        have hkey_p : (partitions prev.ty.names ns r₁)[pi].1 = (partitions prev.ty.names ns r₂)[pi].1 := by
          simp [partitions,hgk]
        rw [hkey_p]
        have hcol_eq : ∀ (m : Nat) (hm : m < aggs.length),
            (match (aggs[m]'hm).2 with | .min _ | .max _ => false | _ => true) = true →
            column (((r₁.zip args₁).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd) m =
            column (((r₂.zip args₂).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd) m := by
          intro m hm hnmm'
          have hcm := hct (aggs[m]'hm) (List.getElem_mem hm)
          have htr_m : ∀ e, (aggs[m]'hm).2.arg = some e → validExpr prev.ty.fields e = true ∧ e.label.trust = .trusted := by
            intro e he; refine ⟨hva _ (List.getElem_mem hm) e he,?_⟩
            cases hxa : (aggs[m]'hm).2 <;> simp [hxa,Agg.arg] at hnmm' he hcm
            all_goals subst he; exact hcm.2.1
          have aux_col : ∀ (xs₁ xs₂ : Rows) (as₁ as₂ : List (List Payload))
              (_hl : xs₁.length = xs₂.length) (ha1' : as₁.length = xs₁.length) (ha2' : as₂.length = xs₂.length),
              (∀ k (h1 : k < xs₁.length) (h2 : k < xs₂.length),
                project prev.ty.names ns (xs₁[k]'h1) = project prev.ty.names ns (xs₂[k]'h2) ∧
                (as₁[k]'(by omega))[m]? = (as₂[k]'(by omega))[m]?) →
              column (((xs₁.zip as₁).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd) m =
              column (((xs₂.zip as₂).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd) m := by
            intro xs₁; induction xs₁ with
            | nil => intro xs₂ as₁ as₂ hl _ _ _; cases xs₂ with | nil => rfl | cons _ _ => simp at hl
            | cons u us ihs =>
              intro xs₂ as₁ as₂ hl ha1' ha2' hstep
              cases xs₂ with | nil => simp at hl | cons v vs =>
              cases as₁ with | nil => simp at ha1' | cons a₁ bs₁ =>
              cases as₂ with | nil => simp at ha2' | cons a₂ bs₂ =>
              have ⟨h0k,h0a⟩ := hstep 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              simp only [List.getElem_cons_zero] at h0k h0a
              have htl := ihs vs bs₁ bs₂ (by simpa using hl) (by simpa using ha1') (by simpa using ha2')
                fun k h1 h2 => hstep (k+1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
              simp only [List.zip_cons_cons,List.filter_cons,h0k]
              cases project prev.ty.names ns v == (partitions prev.ty.names ns r₂)[pi].1 with
              | false => exact htl
              | true =>
                simp only [↓reduceIte,List.map_cons]
                unfold column at htl ⊢
                simp only [List.filterMap_cons,h0a]
                cases a₂[m]? <;> simp [htl]
          exact aux_col r₁ r₂ args₁ args₂ hlen (mapM_length ha₁) (mapM_length ha₂) fun k h1 h2 =>
            ⟨project_trusted_eq (ht₁.2 _ (List.getElem_mem h1)) (ht₂.2 _ (List.getElem_mem h2)) hns_tr (hpk k h1 h2),
             arg_col_eq h1 h2 hm ht₁ ht₂ (hpk k h1 h2) hotr htr_m ha₁ ha₂⟩
        have hagg_iff : ∀ c', aggs.zipIdx.mapM (summaryValue (((r₁.zip args₁).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd)) = .error c' ↔
            aggs.zipIdx.mapM (summaryValue (((r₂.zip args₂).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd)) = .error c' := by
          apply list_mapM_err_iff rfl
          intro m hm1 hm2 c'
          have hm : m < aggs.length := by simpa using hm1
          simp only [List.getElem_zipIdx,Nat.zero_add,summaryValue]
          cases hma : (aggs[m]'hm).2 with
          | min _ => simp [reduce,bind,Except.bind,pure,Except.pure]
          | max _ => simp [reduce,bind,Except.bind,pure,Except.pure]
          | _ => rw [hcol_eq m hm (by simp [hma])]
        cases hs₁ : aggs.zipIdx.mapM (summaryValue (((r₁.zip args₁).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd)) with
        | error ec => rw [(hagg_iff ec).mp hs₁]
        | ok _ =>
          cases hs₂ : aggs.zipIdx.mapM (summaryValue (((r₂.zip args₂).filter fun (r,_) => project prev.ty.names ns r == (partitions prev.ty.names ns r₂)[pi].1).map Prod.snd)) with
          | error ec => have := (hagg_iff ec).mpr hs₂; rw [hs₁] at this; cases this
          | ok _ => simp [pure,Except.pure]

theorem window_err_iff {p : Program} {qty : TableTy} {j : Nat} {ns : List String}
    {os : List Order} {ws : List NamedWin} {prev : Plan} {bags₁ bags₂ : Array Rows} {r₁ r₂ : Rows}
    (hpj : p.plans[j]? = some prev) (hb₁ : bags₁[j]? = some r₁) (hb₂ : bags₂[j]? = some r₂)
    (ht₁ : typedBag prev.ty r₁) (ht₂ : typedBag prev.ty r₂)
    (hvw : ∀ x ∈ ws, ∀ e, x.2.arg = some e → validExpr prev.ty.fields e = true)
    (hct : ∀ x ∈ ws, (match x.2 with
      | .lag e | .lead e => (!(exprUnvalidatedFail e).1 || (prev.ty.axes.trust == .trusted && (exprUnvalidatedFail e).2 == .trusted))
      | _ => prev.ty.axes.trust == .trusted && labelTrusted (prev.ty.labels ns) &&
          labelTrusted (prev.ty.labels (os.map Order.name)) &&
          x.2.arg.all (fun e => e.label.trust == .trusted && (exprUnvalidatedFail e).2 == .trusted)) = true)
    (hprev : projTable trustLevel prev.ty r₁ r₂)
    (hval_tr : planValTrace p ⟨qty,.window j ns os ws⟩ bags₁ = planValTrace p ⟨qty,.window j ns os ws⟩ bags₂) :
    ∀ code, windowRows prev.ty ns os ws r₁ = .error code ↔ windowRows prev.ty ns os ws r₂ = .error code := by
  intro code
  unfold windowRows
  by_cases hll : ∀ x ∈ ws, match x.2 with | .lag _ | .lead _ => true | _ => false
  · have harg_iff : ∀ c, r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) = .error c ↔
        r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) = .error c := by
      rw [arguments_eq_mapM,arguments_eq_mapM]
      by_cases hany : ∃ x ∈ ws, ∃ e, x.2.arg = some e ∧ (exprUnvalidatedFail e).1 = true
      · obtain ⟨x0,hx0,e0,he0,hc0⟩ := hany
        have hax : prev.ty.axes.trust = .trusted := by
          have := hct x0 hx0; have hm0 := hll x0 hx0
          cases hw0 : x0.2 <;> simp [hw0,Win.arg] at hm0 he0 this
          all_goals subst he0; simp [hc0] at this; exact this.1
        obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
        have hpr := hprev (by simp [trustLevel,hm])
        simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
        have hotr := planValTrace_ordered_eq (q := ⟨qty,.window j ns os ws⟩) rfl hpj hb₁ hb₂ hax hval_tr
        exact mapM_rows_ordered_err_iff (mk := fun _ p => p) (fin := fun _ ys => ys) ht₁.2 ht₂.2 hpr
          (fun x hx e he => by
            refine ⟨hvw x hx e he,?_⟩
            have := hct x hx; have hmx := hll x hx
            cases hwx : x.2 <;> simp [hwx,Win.arg] at hmx he this
            all_goals rw [he] at this; cases hce : (exprUnvalidatedFail e).1 <;> simp_all)
          hotr
      · have hall_f : ∀ x ∈ ws, ∀ e, x.2.arg = some e → validExpr prev.ty.fields e = true ∧ (exprUnvalidatedFail e).1 = false := by
          intro x hx e he; refine ⟨hvw x hx e he,?_⟩
          cases hce : (exprUnvalidatedFail e).1 with
          | false => rfl
          | true => exact absurd ⟨x,hx,e,he,hce⟩ hany
        intro c
        have hve := planValTrace_hasValErr (q := ⟨qty,.window j ns os ws⟩) rfl hpj hb₁ hb₂ hval_tr
        have hmid : (c = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) (ws.filterMap fun x => x.2.arg) r₁ = true) ↔
            (c = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) (ws.filterMap fun x => x.2.arg) r₂ = true) := by
          simpa [TableTy.names,opExprs] using congrArg (fun b => c = .validation ∧ b = true) hve
        exact (mapM_rows_valOnly_err (mk := fun _ p => p) (fin := fun _ ys => ys) ht₁.2 hall_f c).trans
          (hmid.trans (mapM_rows_valOnly_err (mk := fun _ p => p) (fin := fun _ ys => ys) ht₂.2 hall_f c).symm)
    cases ha₁ : r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) with
    | error c => rw [(harg_iff c).mp ha₁]; simp [bind,Except.bind]
    | ok args₁ =>
      cases ha₂ : r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) with
      | error c => have := (harg_iff c).mpr ha₂; rw [ha₁] at this; cases this
      | ok args₂ =>
        obtain ⟨o₁,ho₁⟩ := window_allLagLead_ok (t := prev.ty) (ns := ns) (os := os) (rows := r₁) (args := args₁) hll
        obtain ⟨o₂,ho₂⟩ := window_allLagLead_ok (t := prev.ty) (ns := ns) (os := os) (rows := r₂) (args := args₂) hll
        simp only [bind,Except.bind] at ho₁ ho₂ ⊢
        rw [ho₁,ho₂]; simp
  · have hex : ∃ x ∈ ws, (match x.2 with | .lag _ | .lead _ => false | _ => true) = true :=
      Classical.byContradiction fun h => hll fun x hx => by
        cases hxw : x.2
        all_goals try rfl
        all_goals exact absurd ⟨x,hx,by simp [hxw]⟩ h
    obtain ⟨x0,hx0,hnll⟩ := hex
    have hct0 := hct x0 hx0
    have ⟨hax,hns_tr,hos_tr⟩ : prev.ty.axes.trust = .trusted ∧ labelTrusted (prev.ty.labels ns) = true ∧
        labelTrusted (prev.ty.labels (os.map Order.name)) = true := by
      cases hxw : x0.2 <;> simp [hxw] at hnll hct0
      all_goals exact ⟨hct0.1.1.1,hct0.1.1.2,hct0.1.2⟩
    obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
    have hpr := hprev (by simp [trustLevel,hm])
    simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
    have hotr := planValTrace_ordered_eq (q := ⟨qty,.window j ns os ws⟩) rfl hpj hb₁ hb₂ hax hval_tr
    have harg_iff : ∀ c, r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) = .error c ↔
        r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) = .error c := by
      rw [arguments_eq_mapM,arguments_eq_mapM]
      exact mapM_rows_ordered_err_iff (mk := fun _ p => p) (fin := fun _ ys => ys) ht₁.2 ht₂.2 hpr
        (fun x hx e he => by
          refine ⟨hvw x hx e he,?_⟩
          have hcx := hct x hx
          cases hxw : x.2 <;> simp [hxw,Win.arg] at he hcx
          · rw [he] at hcx; cases hce : (exprUnvalidatedFail e).1 <;> simp_all
          · rw [he] at hcx; cases hce : (exprUnvalidatedFail e).1 <;> simp_all
          all_goals rw [he] at hcx; simp [hcx.2.2])
        hotr
    cases ha₁ : r₁.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) with
    | error c => rw [(harg_iff c).mp ha₁]; simp [bind,Except.bind]
    | ok args₁ =>
      cases ha₂ : r₂.mapM (arguments prev.ty.names (fun x => x.2.arg) ws) with
      | error c => have := (harg_iff c).mpr ha₂; rw [ha₁] at this; cases this
      | ok args₂ =>
        have hlen : r₁.length = r₂.length := by have := congrArg List.length hpr; simpa using this
        have hpk : ∀ k (h1 : k < r₁.length) (h2 : k < r₂.length),
            projRow trustLevel prev.ty.fields (r₁[k]'h1) = projRow trustLevel prev.ty.fields (r₂[k]'h2) := by
          intro k h1 h2; have := congrArg (·[k]?) hpr; simp [h1,h2] at this; exact this
        simp only [bind,Except.bind]
        apply list_mapM_err_iff (by simp [hlen])
        intro ri hr1 hr2 c
        have hri1 : ri < r₁.length := by simpa using hr1
        have hri2 : ri < r₂.length := by simpa using hr2
        simp only [List.getElem_zipIdx,Nat.zero_add]
        let s₁ := windowOrder prev.ty ns os r₁ (r₁[ri]'hri1)
        let s₂ := windowOrder prev.ty ns os r₂ (r₂[ri]'hri2)
        have hsnd : s₁.map Prod.snd = s₂.map Prod.snd :=
          windowOrder_snd_eq hri1 hri2 ht₁ ht₂ hns_tr hos_tr hpr
        have hk_eq : s₁.findIdx (·.2 == ri) = s₂.findIdx (·.2 == ri) := by
          have aux_f : ∀ {α : Type} (xs ys : List (α × Nat)) (t : Nat),
              xs.map Prod.snd = ys.map Prod.snd → xs.findIdx (·.2 == t) = ys.findIdx (·.2 == t) := by
            intro α xs; induction xs with
            | nil => intro ys _ heq; cases ys with | nil => rfl | cons _ _ => simp at heq
            | cons a as iha =>
              intro ys t heq; cases ys with | nil => simp at heq | cons b bs =>
              simp only [List.map_cons,List.cons.injEq] at heq
              simp only [List.findIdx_cons,heq.1]; cases (b.2 == t) <;> simp [iha bs t heq.2]
          exact aux_f s₁ s₂ ri hsnd
        have hmem_wo : ∀ {rs : Rows} {r : List Value} (p : List Value × Nat),
            p ∈ windowOrder prev.ty ns os rs r → ∃ h : p.2 < rs.length, p.1 = rs[p.2]'h := by
          intro rs r pair hp'
          have hmemf := (List.mergeSort_perm _ _).subset hp'
          obtain ⟨m,hm,hget⟩ := List.getElem_of_mem (List.mem_filter.mp hmemf).1
          rw [List.getElem_zipIdx] at hget; simp only [Nat.zero_add] at hget
          have hm' : m < rs.length := by simpa using hm
          rcases pair with ⟨pv,pi⟩; simp only [Prod.mk.injEq] at hget
          obtain ⟨h1,rfl⟩ := hget; exact ⟨hm',h1.symm⟩
        have hrank_eq : s₁.findIdx (fun x => rowOrder prev.ty.names x.1 (r₁[ri]'hri1) os == .eq) =
            s₂.findIdx (fun x => rowOrder prev.ty.names x.1 (r₂[ri]'hri2) os == .eq) := by
          have aux_r : ∀ (xs ys : List (List Value × Nat)),
              xs.map Prod.snd = ys.map Prod.snd →
              (∀ p ∈ xs, ∃ h : p.2 < r₁.length, p.1 = r₁[p.2]'h) →
              (∀ p ∈ ys, ∃ h : p.2 < r₂.length, p.1 = r₂[p.2]'h) →
              xs.findIdx (fun x => rowOrder prev.ty.names x.1 (r₁[ri]'hri1) os == .eq) =
              ys.findIdx (fun x => rowOrder prev.ty.names x.1 (r₂[ri]'hri2) os == .eq) := by
            intro xs; induction xs with
            | nil => intro ys heq _ _; cases ys with | nil => rfl | cons _ _ => simp at heq
            | cons a as iha =>
              intro ys heq hxa hya; cases ys with | nil => simp at heq | cons b bs =>
              simp only [List.map_cons,List.cons.injEq] at heq
              obtain ⟨ia,ha⟩ := hxa a List.mem_cons_self; obtain ⟨ib,hb⟩ := hya b List.mem_cons_self
              have ha12 : r₁[a.2]'ia = r₁[b.2]'(heq.1 ▸ ia) := by congr 1; exact heq.1
              have hpa : projRow trustLevel prev.ty.fields a.1 = projRow trustLevel prev.ty.fields b.1 := by
                rw [ha,hb,ha12]; exact hpk b.2 (heq.1 ▸ ia) ib
              have hord := rowOrder_trusted_eq (ha ▸ ht₁.2 _ (List.getElem_mem ia)) (hb ▸ ht₂.2 _ (List.getElem_mem ib))
                (ht₁.2 _ (List.getElem_mem hri1)) (ht₂.2 _ (List.getElem_mem hri2)) hos_tr hpa (hpk ri hri1 hri2)
              simp only [List.findIdx_cons,hord]
              cases rowOrder prev.ty.names b.1 (r₂[ri]'hri2) os == .eq
              · exact congrArg Nat.succ (iha bs heq.2 (fun p hp => hxa p (List.mem_cons_of_mem _ hp))
                  (fun p hp => hya p (List.mem_cons_of_mem _ hp)))
              · rfl
          exact aux_r s₁ s₂ hsnd hmem_wo hmem_wo
        have hw_iff : ∀ c', ws.zipIdx.mapM (windowValue (s₁.filterMap fun x => args₁[x.2]?) (s₁.findIdx (·.2 == ri))
              (s₁.findIdx fun x => rowOrder prev.ty.names x.1 (r₁[ri]'hri1) os == .eq)) = .error c' ↔
            ws.zipIdx.mapM (windowValue (s₂.filterMap fun x => args₂[x.2]?) (s₂.findIdx (·.2 == ri))
              (s₂.findIdx fun x => rowOrder prev.ty.names x.1 (r₂[ri]'hri2) os == .eq)) = .error c' := by
          rw [hk_eq,hrank_eq]
          apply list_mapM_err_iff rfl
          intro m hm1 hm2 c'
          have hm : m < ws.length := by simpa using hm1
          simp only [List.getElem_zipIdx,Nat.zero_add,windowValue]
          cases hmw : (ws[m]'hm).2 with
          | lag _ => simp [windowPayload,bind,Except.bind,pure,Except.pure]
          | lead _ => simp [windowPayload,bind,Except.bind,pure,Except.pure]
          | rowNumber => simp [windowPayload]
          | rank => simp [windowPayload]
          | _ =>
            have hcm := hct (ws[m]'hm) (List.getElem_mem hm)
            have htr_m : ∀ e, (ws[m]'hm).2.arg = some e → validExpr prev.ty.fields e = true ∧ e.label.trust = .trusted := by
              intro e he; refine ⟨hvw _ (List.getElem_mem hm) e he,?_⟩
              cases hxw : (ws[m]'hm).2 <;> simp [hxw,Win.arg] at hmw he hcm
              all_goals subst he; exact hcm.2.1
            have hidx_eq : ∀ (k : Nat), (args₁[k]?.bind (·[m]?)) = (args₂[k]?.bind (·[m]?)) := by
              intro k
              by_cases hk1 : k < r₁.length
              · have hk2 : k < r₂.length := by omega
                rw [List.getElem?_eq_getElem (by rw [mapM_length ha₁]; exact hk1),
                  List.getElem?_eq_getElem (by rw [mapM_length ha₂]; exact hk2),
                  Option.bind_some,Option.bind_some]
                exact arg_col_eq hk1 hk2 hm ht₁ ht₂ (hpk k hk1 hk2) hotr htr_m ha₁ ha₂
              · rw [List.getElem?_eq_none (by rw [mapM_length ha₁]; omega),
                  List.getElem?_eq_none (by rw [mapM_length ha₂]; omega)]
            have aux_w : ∀ (xs ys : List (List Value × Nat)), xs.map Prod.snd = ys.map Prod.snd →
                column (xs.filterMap fun x => args₁[x.2]?) m = column (ys.filterMap fun x => args₂[x.2]?) m := by
              intro xs; induction xs with
              | nil => intro ys heq; cases ys with | nil => rfl | cons _ _ => simp at heq
              | cons a as iha =>
                intro ys heq; cases ys with | nil => simp at heq | cons b bs =>
                simp only [List.map_cons,List.cons.injEq] at heq
                have htl := iha bs heq.2
                have hbi := hidx_eq b.2
                simp only [column,List.filterMap_cons] at htl ⊢
                rw [heq.1]
                cases ha1k : args₁[b.2]? with
                | none =>
                  cases ha2k : args₂[b.2]? with
                  | none => exact htl
                  | some v₂ =>
                    simp only [ha1k,ha2k,Option.bind_none,Option.bind_some] at hbi
                    simp only [List.filterMap_cons,← hbi]; exact htl
                | some v₁ =>
                  cases ha2k : args₂[b.2]? with
                  | none =>
                    simp only [ha1k,ha2k,Option.bind_none,Option.bind_some] at hbi
                    simp only [List.filterMap_cons,hbi]; exact htl
                  | some v₂ =>
                    simp only [ha1k,ha2k,Option.bind_some] at hbi
                    simp only [List.filterMap_cons,hbi]
                    cases v₂[m]? <;> simp [htl]
            rw [aux_w s₁ s₂ hsnd]
        cases hw₁ : ws.zipIdx.mapM (windowValue (s₁.filterMap fun x => args₁[x.2]?) (s₁.findIdx (·.2 == ri))
              (s₁.findIdx fun x => rowOrder prev.ty.names x.1 (r₁[ri]'hri1) os == .eq)) with
        | error ec => rw [(hw_iff ec).mp hw₁]
        | ok _ =>
          cases hw₂ : ws.zipIdx.mapM (windowValue (s₂.filterMap fun x => args₂[x.2]?) (s₂.findIdx (·.2 == ri))
              (s₂.findIdx fun x => rowOrder prev.ty.names x.1 (r₂[ri]'hri2) os == .eq)) with
          | error ec => have := (hw_iff ec).mpr hw₂; rw [hw₁] at this; cases this
          | ok _ => simp [pure,Except.pure]

end DanaCore
