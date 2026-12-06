import DanaCore.IntegrityPlan

namespace DanaCore

def summarizedOk (p : Program) (bags : Array Rows) : Prop :=
  ∀ (j : Nat) (q : Plan) (base : Nat) (ns : List String) (aggs : List NamedAgg) (rows : Rows),
    p.plans[j]? = some q → q.op = .summarize base ns aggs →
    bags[j]?.isSome → bags[base]? = some rows →
    ∀ x ∈ rows, ∀ a ∈ aggs, ∀ e, a.2.arg = some e →
      ∃ v, evalExpr (((p.plans[base]?.map fun (b : Plan) => b.ty.names).getD []).zip x) e = .ok v

theorem summarizedOk_empty (p : Program) : summarizedOk p #[] := by
  intro j _ _ _ _ _ _ _ hj; simp at hj

theorem mapM_getElem_eq {α β : Type} {f : α → Except Code β} {xs : List α} {ys : List β}
    (hm : xs.mapM f = .ok ys) :
    ∀ k (hk : k < xs.length), f (xs[k]'hk) = .ok (ys[k]'(by rw [mapM_length hm]; exact hk)) := by
  induction xs generalizing ys with
  | nil => intro k hk; cases hk
  | cons u us ih =>
    intro k hk
    rw [List.mapM_cons] at hm
    cases hfu : f u with
    | error _ => rw [hfu] at hm; cases hm
    | ok v =>
      rw [hfu] at hm
      cases htl : us.mapM f with
      | error _ => rw [htl] at hm; cases hm
      | ok vs =>
        rw [htl] at hm; cases hm
        cases k with
        | zero => exact hfu
        | succ k' => exact ih htl k' (Nat.lt_of_succ_lt_succ hk)

theorem mapM_ok_of_forall {α β : Type} {f : α → Except Code β} {xs : List α}
    (h : ∀ x ∈ xs, ∃ y, f x = .ok y) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := h x List.mem_cons_self
    obtain ⟨ys,hys⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y::ys,by rw [List.mapM_cons,hy,hys]; rfl⟩

private theorem filterAuxM_ok {α : Type} {f : α → Except Code Bool} {xs acc : List α}
    (h : ∀ x ∈ xs, ∃ b, f x = .ok b) : ∃ res, List.filterAuxM f xs acc = .ok res := by
  induction xs generalizing acc with
  | nil => exact ⟨acc,rfl⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := h x List.mem_cons_self
    unfold List.filterAuxM
    simp only [hb,bind,Except.bind]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem filterM_ok_of_forall {α : Type} {f : α → Except Code Bool} {xs : List α}
    (h : ∀ x ∈ xs, ∃ b, f x = .ok b) : ∃ res, xs.filterM f = .ok res := by
  unfold List.filterM
  obtain ⟨res,hres⟩ := filterAuxM_ok (acc := []) h
  exact ⟨res.reverse,by rw [hres]; rfl⟩

theorem summarizedOk_push {p : Program} {ctx : Context} {inputs : Array (Rows × Rows)}
    {bags : Array Rows} {perms : List Permutation} {macs : List MacEntry} {q : Plan} {out : Rows}
    (hchk : check p (some ctx) = .ok ()) (hq : p.plans[bags.size]? = some q)
    (hok : summarizedOk p bags)
    (hev : evalPlan p bags.size q inputs bags perms macs = .ok out) :
    summarizedOk p (bags.push out) := by
  intro j qj base ns aggs rows hpj hop hjs hbr x hx a ha e harg
  have hinf : inferPlan p j qj.op (some ctx) = .ok qj.ty :=
    (graph_checked hchk).2 (qj,j) (List.mem_zipIdx_iff_getElem?.mpr hpj)
  obtain ⟨raw,hraw,_,_,_,_,_⟩ := inferPlan_raw_fields hinf
  rw [hop] at hraw; unfold inferRaw at hraw
  obtain ⟨tb,htb,_⟩ := ok_bind hraw
  obtain ⟨hblt,bp,hbp,rfl⟩ := priorTy_some htb
  by_cases hlt : j < bags.size
  · have hjs' : bags[j]?.isSome := by rw [Array.getElem?_eq_getElem hlt]; rfl
    have hbl : base < bags.size := Nat.lt_trans hblt hlt
    have hbr' : bags[base]? = some rows := by
      rw [Array.getElem?_push_lt hbl] at hbr
      rw [Array.getElem?_eq_getElem hbl]; exact hbr
    exact hok j qj base ns aggs rows hpj hop hjs' hbr' x hx a ha e harg
  · have hjeq : j = bags.size := by
      have : j < (bags.push out).size := by
        cases hg : (bags.push out)[j]? with
        | none => simp [hg] at hjs
        | some _ => exact (Array.getElem?_eq_some_iff.mp hg).1
      rw [Array.size_push] at this; omega
    subst hjeq
    rw [hq] at hpj; cases hpj
    have hbr' : bags[base]? = some rows := by
      rw [Array.getElem?_push_lt hblt] at hbr
      rw [Array.getElem?_eq_getElem hblt]; exact hbr
    unfold evalPlan at hev; rw [hop] at hev
    simp only [hbp,hbr'] at hev
    unfold summarize at hev
    have hsum : (do
        let args ← rows.mapM (arguments bp.ty.names (fun (x : NamedAgg) => x.2.arg) aggs)
        let key := project bp.ty.names ns
        (partitions bp.ty.names ns rows).mapM fun (pair : List Value × Rows) => do
          let group := (rows.zip args).filter (fun (p : List Value × List Payload) => key p.1 == pair.1)
          return pair.1 ++ (← aggs.zipIdx.mapM (summaryValue (group.map Prod.snd)))) = .ok out := hev
    cases hargs : rows.mapM (arguments bp.ty.names (fun (y : NamedAgg) => y.2.arg) aggs) with
    | error _ => rw [hargs] at hsum; cases hsum
    | ok argss =>
      obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp hx
      have harg_k := mapM_getElem_eq hargs k hk
      rw [hget] at harg_k
      unfold arguments at harg_k
      obtain ⟨m,hm,hgeta⟩ := List.mem_iff_getElem.mp ha
      have hpy := mapM_getElem_eq harg_k m hm
      rw [hgeta] at hpy; unfold argument at hpy; dsimp only at hpy; rw [harg] at hpy; dsimp only at hpy
      cases he : evalExpr (bp.ty.names.zip x) e with
      | error _ => rw [he] at hpy; cases hpy
      | ok v => exact ⟨v,by simpa [hbp] using he⟩

theorem suppressionFlags_ok {t : TableTy} {ns : List String} {aggs : List NamedAgg}
    {rows summary : Rows} {k : Nat} {person : String}
    (hall : ∀ x ∈ rows, ∀ a ∈ aggs, ∀ e, a.2.arg = some e → ∃ v, evalExpr (t.names.zip x) e = .ok v) :
    ∃ fl, suppressionFlags t ns aggs rows summary k person = .ok fl := by
  unfold suppressionFlags
  apply mapM_ok_of_forall
  intro measure hm
  have hm_ok : ∀ a, measure = some a → ∀ e, a.arg = some e → ∀ x ∈ rows, ∃ v, evalExpr (t.names.zip x) e = .ok v := by
    intro a ha e harg x hx
    rcases List.mem_cons.mp hm with rfl|ht
    · cases ha
    · obtain ⟨na,hna,heq⟩ := List.mem_map.mp ht
      have hna_eq : na.2 = a := Option.some.inj (heq.trans ha)
      exact hall x hx na hna e (hna_eq.symm ▸ harg)
  have hcounts : ∃ cnts, summary.mapM (fun (r : List Value) => do
      let key := r.take ns.length
      let group := rows.filter (fun x => project t.names ns x == key)
      let contributors ← group.filterM fun x => do
        let some a := measure | return true
        let some e := a.arg | return true
        let v := (← evalExpr (t.names.zip x) e).payload
        return contributesValue a v
      return ((contributors.map (project t.names [person])).eraseDups.length,(put key).render)) = .ok cnts := by
    apply mapM_ok_of_forall
    intro r _
    have hflt : ∃ cs, (rows.filter fun x => project t.names ns x == r.take ns.length).filterM (fun x => do
        let some a := measure | return true
        let some e := a.arg | return true
        let v := (← evalExpr (t.names.zip x) e).payload
        return contributesValue a v) = .ok cs := by
      apply filterM_ok_of_forall
      intro x hx
      cases measure with
      | none => exact ⟨true,rfl⟩
      | some a =>
        cases harg : a.arg with
        | none => exact ⟨true,by simp [harg]; rfl⟩
        | some e =>
          obtain ⟨v,hv⟩ := hm_ok a rfl e harg x (List.mem_filter.mp hx).1
          exact ⟨contributesValue a v.payload,by simp [harg,hv]; rfl⟩
    obtain ⟨cs,hcs⟩ := hflt
    exact ⟨((cs.map (project t.names [person])).eraseDups.length,(put (r.take ns.length)).render),by dsimp only; rw [hcs]; rfl⟩
  obtain ⟨cnts,hcnts⟩ := hcounts
  exact ⟨complement k cnts,congrArg (· >>= fun counts => pure (complement k counts)) hcnts⟩

theorem evalExpr_valOnly_err {fs : List Field} {r : List Value} {e : Expr}
    (hal : aligned fs r) (hval : validExpr fs e = true) (hno : (exprUnvalidatedFail e).1 = false) :
    ∀ code, evalExpr ((fs.map Field.name).zip r) e = .error code ↔
      code = .validation ∧ eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e) = true := by
  intro code
  constructor
  · intro herr
    have hc : code = .validation := by
      rcases eval_error_cases hal hval herr with h1|h2
      · exact absurd (h1 ▸ herr) (no_arith_when_false hal hval hno)
      · exact h2
    subst hc
    obtain ⟨path,hp⟩ := error_validation_mem hal hval [] herr
    refine ⟨rfl,List.any_eq_true.mpr ⟨(path,.error .validation),hp,rfl⟩⟩
  · rintro ⟨rfl,hev⟩
    obtain ⟨pair,hp,hmatch⟩ := List.any_eq_true.mp hev
    have hp2 : pair.2 = .error .validation := by
      cases h2 : pair.2 with
      | ok _ => simp [h2] at hmatch
      | error c => cases c <;> simp [h2] at hmatch ⊢
    by_cases hres : evalExpr ((fs.map Field.name).zip r) e = .error .validation
    · exact hres
    · exact absurd hp2 (ne_validation_no_err hal hval [] hres pair hp)

theorem evalExpr_control_err_iff {fs : List Field} {r₁ r₂ : List Value} {e : Expr}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (hp : projRow trustLevel fs r₁ = projRow trustLevel fs r₂)
    (hval : validExpr fs e = true)
    (htr : exprValidations [] ((fs.map Field.name).zip r₁) e =
      exprValidations [] ((fs.map Field.name).zip r₂) e)
    (hok : (!(exprUnvalidatedFail e).1 || (exprUnvalidatedFail e).2 == .trusted) = true) :
    ∀ code, evalExpr ((fs.map Field.name).zip r₁) e = .error code ↔
      evalExpr ((fs.map Field.name).zip r₂) e = .error code := by
  cases hc : (exprUnvalidatedFail e).1 with
  | false =>
    intro code
    rw [evalExpr_valOnly_err h₁ hval hc,evalExpr_valOnly_err h₂ hval hc,htr]
  | true =>
    simp only [hc,Bool.not_true,Bool.false_or,beq_iff_eq] at hok
    exact (expr_ni_trust h₁ h₂ hp hval htr).2 hok

theorem planValTrace_hasValErr {p : Program} {q : Plan} {j : Nat} {prev : Plan}
    {bags₁ bags₂ : Array Rows} {r₁ r₂ : Rows}
    (hpar : opExprParent q.op = some j) (hpj : p.plans[j]? = some prev)
    (hb₁ : bags₁[j]? = some r₁) (hb₂ : bags₂[j]? = some r₂)
    (htr : planValTrace p q bags₁ = planValTrace p q bags₂) :
    rowsHaveValErr prev.ty.names (opExprs q.op) r₁ = rowsHaveValErr prev.ty.names (opExprs q.op) r₂ := by
  unfold planValTrace at htr
  simp only [hpar,hpj,hb₁,hb₂] at htr
  by_cases hm : prev.ty.membership.trust == .untrusted
  · simp only [hm,↓reduceIte,PlanValTrace.failOnly.injEq] at htr; exact htr
  · simp only [hm,Bool.false_eq_true,↓reduceIte] at htr
    have row_any : ∀ r, (opExprs q.op).any (fun e => eventsHaveValErr (exprValidations [] (prev.ty.names.zip r) e)) =
        (rowExprTrace prev.ty.names (opExprs q.op) r).any eventsHaveValErr := by
      intro r; simp [rowExprTrace,List.any_map]; rfl
    by_cases ho : prev.ty.order.trust == .trusted
    · simp only [ho,↓reduceIte,PlanValTrace.ordered.injEq] at htr
      unfold rowsHaveValErr
      have h1 : r₁.any (fun r => (opExprs q.op).any fun e => eventsHaveValErr (exprValidations [] (prev.ty.names.zip r) e)) =
          (r₁.map (rowExprTrace prev.ty.names (opExprs q.op))).any (fun evs => evs.any eventsHaveValErr) := by
        simp [List.any_map,row_any]; rfl
      have h2 : r₂.any (fun r => (opExprs q.op).any fun e => eventsHaveValErr (exprValidations [] (prev.ty.names.zip r) e)) =
          (r₂.map (rowExprTrace prev.ty.names (opExprs q.op))).any (fun evs => evs.any eventsHaveValErr) := by
        simp [List.any_map,row_any]; rfl
      rw [h1,h2,htr]
    · simp only [ho,Bool.false_eq_true,↓reduceIte,PlanValTrace.unordered.injEq] at htr
      have hperm := perm_of_quot_eq htr
      unfold rowsHaveValErr
      have h1 : r₁.any (fun r => (opExprs q.op).any fun e => eventsHaveValErr (exprValidations [] (prev.ty.names.zip r) e)) =
          (r₁.map fun r => (projRow trustLevel prev.ty.fields r,rowExprTrace prev.ty.names (opExprs q.op) r)).any
            (fun pair => pair.2.any eventsHaveValErr) := by
        simp [List.any_map,row_any]; rfl
      have h2 : r₂.any (fun r => (opExprs q.op).any fun e => eventsHaveValErr (exprValidations [] (prev.ty.names.zip r) e)) =
          (r₂.map fun r => (projRow trustLevel prev.ty.fields r,rowExprTrace prev.ty.names (opExprs q.op) r)).any
            (fun pair => pair.2.any eventsHaveValErr) := by
        simp [List.any_map,row_any]; rfl
      rw [h1,h2]
      exact Bool.eq_iff_iff.mpr ⟨fun h => by
        obtain ⟨x,hx,hp⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr ⟨x,hperm.subset hx,hp⟩,
        fun h => by
        obtain ⟨x,hx,hp⟩ := List.any_eq_true.mp h
        exact List.any_eq_true.mpr ⟨x,hperm.symm.subset hx,hp⟩⟩

theorem planValTrace_ordered_eq {p : Program} {q : Plan} {j : Nat} {prev : Plan}
    {bags₁ bags₂ : Array Rows} {r₁ r₂ : Rows}
    (hpar : opExprParent q.op = some j) (hpj : p.plans[j]? = some prev)
    (hb₁ : bags₁[j]? = some r₁) (hb₂ : bags₂[j]? = some r₂)
    (hax : prev.ty.axes.trust = .trusted)
    (htr : planValTrace p q bags₁ = planValTrace p q bags₂) :
    r₁.map (rowExprTrace prev.ty.names (opExprs q.op)) = r₂.map (rowExprTrace prev.ty.names (opExprs q.op)) := by
  obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
  unfold planValTrace at htr
  have hmu : (prev.ty.membership.trust == .untrusted) = false := by simp [hm]
  have hot : (prev.ty.order.trust == .trusted) = true := by simp [ho]
  simp only [hpar,hpj,hb₁,hb₂,hmu,hot,Bool.false_eq_true,↓reduceIte,PlanValTrace.ordered.injEq] at htr
  exact htr

theorem whereRows_valOnly_err {fs : List Field} {e : Expr} {rows : Rows}
    (hal : ∀ r ∈ rows, aligned fs r) (hval : validExpr fs e = true) (hno : (exprUnvalidatedFail e).1 = false) :
    ∀ code, whereRows (fs.map Field.name) e rows = .error code ↔
      code = .validation ∧ rowsHaveValErr (fs.map Field.name) [e] rows = true := by
  induction rows with
  | nil => intro code; simp [whereRows,rowsHaveValErr]
  | cons r rs ih =>
    intro code
    have hhead := evalExpr_valOnly_err (hal r List.mem_cons_self) hval hno
    have htail := ih (fun x hx => hal x (List.mem_cons_of_mem _ hx))
    unfold whereRows
    cases he : evalExpr ((fs.map Field.name).zip r) e with
    | error c =>
      have ⟨hc,hev⟩ := (hhead c).mp he
      subst hc
      simp only [rowsHaveValErr,List.any_cons,List.any_nil,Bool.or_false,hev,Bool.true_or,and_true,Except.error.injEq]
      exact eq_comm
    | ok v =>
      have hnev : eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e) = false := by
        cases hv : eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e) with
        | false => rfl
        | true => have := (hhead .validation).mpr ⟨rfl,hv⟩; rw [he] at this; cases this
      cases hwr : whereRows (fs.map Field.name) e rs with
      | error c =>
        have ⟨hc,hrt⟩ := (htail c).mp hwr
        subst hc
        have hrhs : rowsHaveValErr (fs.map Field.name) [e] (r::rs) = true := by
          unfold rowsHaveValErr at hrt ⊢; rw [List.any_cons,hrt]; simp
        simp only [hrhs,and_true,Except.error.injEq]; exact eq_comm
      | ok rest =>
        have hnrt : rowsHaveValErr (fs.map Field.name) [e] rs = false := by
          cases hr : rowsHaveValErr (fs.map Field.name) [e] rs with
          | false => rfl
          | true => have := (htail .validation).mpr ⟨rfl,hr⟩; rw [hwr] at this; cases this
        have hrhs : rowsHaveValErr (fs.map Field.name) [e] (r::rs) = false := by
          unfold rowsHaveValErr at hnrt ⊢; rw [List.any_cons,hnrt]; simp [hnev]
        simp [hrhs]

private theorem mapM_row_valOnly_err {α β : Type} {fs : List Field} {r : List Value}
    {ops : List α} {arg : α → Option Expr} {mk : α → Payload → β}
    (hal : aligned fs r)
    (hvalid : ∀ x ∈ ops, ∀ e, arg x = some e → validExpr fs e = true ∧ (exprUnvalidatedFail e).1 = false) :
    ∀ code, ops.mapM (fun x => match arg x with
        | none => Except.ok (mk x (.bool true))
        | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload)) = .error code ↔
      code = .validation ∧ (ops.filterMap arg).any (fun e => eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e)) = true := by
  induction ops with
  | nil => intro code; simp [pure,Except.pure]
  | cons x xs ih =>
    intro code
    have htail := ih (fun y hy => hvalid y (List.mem_cons_of_mem _ hy))
    rw [List.mapM_cons]
    cases harg : arg x with
    | none =>
      simp only [List.filterMap_cons,harg]
      cases hm : xs.mapM (fun y => match arg y with
          | none => Except.ok (mk y (.bool true))
          | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk y v.payload)) with
      | error c =>
        have ⟨hc,hv⟩ := (htail c).mp hm; subst hc
        simp only [hv,bind,Except.bind,and_true,Except.error.injEq]; exact eq_comm
      | ok _ =>
        have hnv : (xs.filterMap arg).any (fun e => eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e)) = false := by
          cases h : (xs.filterMap arg).any (fun e => eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e)) with
          | false => rfl
          | true => have := (htail .validation).mpr ⟨rfl,h⟩; rw [hm] at this; cases this
        simp [hnv,bind,Except.bind,pure,Except.pure]
    | some e =>
      simp only [List.filterMap_cons,harg]
      obtain ⟨hv,hno⟩ := hvalid x List.mem_cons_self e harg
      have hhead := evalExpr_valOnly_err hal hv hno
      cases he : evalExpr ((fs.map Field.name).zip r) e with
      | error c =>
        have ⟨hc,hev⟩ := (hhead c).mp he; subst hc
        simp only [List.any_cons,hev,Bool.true_or,Except.map,bind,Except.bind,and_true,Except.error.injEq]
        exact eq_comm
      | ok _ =>
        have hnev : eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e) = false := by
          cases h : eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e) with
          | false => rfl
          | true => have := (hhead .validation).mpr ⟨rfl,h⟩; rw [he] at this; cases this
        cases hm : xs.mapM (fun y => match arg y with
            | none => Except.ok (mk y (.bool true))
            | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk y v.payload)) with
        | error c =>
          have ⟨hc,hrt⟩ := (htail c).mp hm; subst hc
          simp only [List.any_cons,hnev,Bool.false_or,hrt,Except.map,bind,Except.bind,and_true,Except.error.injEq]
          exact eq_comm
        | ok _ =>
          have hnv : (xs.filterMap arg).any (fun e => eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e)) = false := by
            cases h : (xs.filterMap arg).any (fun e => eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e)) with
            | false => rfl
            | true => have := (htail .validation).mpr ⟨rfl,h⟩; rw [hm] at this; cases this
          simp [hnev,hnv,Except.map,bind,Except.bind,pure,Except.pure]

theorem mapM_rows_valOnly_err {α β γ : Type} {fs : List Field} {rows : Rows}
    {ops : List α} {arg : α → Option Expr} {mk : α → Payload → β} {fin : List Value → List β → γ}
    (hal : ∀ r ∈ rows, aligned fs r)
    (hvalid : ∀ x ∈ ops, ∀ e, arg x = some e → validExpr fs e = true ∧ (exprUnvalidatedFail e).1 = false) :
    ∀ code, rows.mapM (fun r => (ops.mapM (fun x => match arg x with
        | none => Except.ok (mk x (.bool true))
        | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload))).map (fin r)) = .error code ↔
      code = .validation ∧ rowsHaveValErr (fs.map Field.name) (ops.filterMap arg) rows = true := by
  induction rows with
  | nil => intro code; simp [rowsHaveValErr,pure,Except.pure]
  | cons r rs ih =>
    intro code
    have hhead := mapM_row_valOnly_err (mk := mk) (hal r List.mem_cons_self) hvalid
    have htail := ih (fun x hx => hal x (List.mem_cons_of_mem _ hx))
    rw [List.mapM_cons]
    cases hm : ops.mapM (fun x => match arg x with
        | none => Except.ok (mk x (.bool true))
        | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload)) with
    | error c =>
      have ⟨hc,hev⟩ := (hhead c).mp hm; subst hc
      simp only [rowsHaveValErr,List.any_cons,hev,Bool.true_or,Except.map,bind,Except.bind,and_true,Except.error.injEq]
      exact eq_comm
    | ok _ =>
      have hnev : (ops.filterMap arg).any (fun e => eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e)) = false := by
        cases h : (ops.filterMap arg).any (fun e => eventsHaveValErr (exprValidations [] ((fs.map Field.name).zip r) e)) with
        | false => rfl
        | true => have := (hhead .validation).mpr ⟨rfl,h⟩; rw [hm] at this; cases this
      cases hrest : rs.mapM (fun r => (ops.mapM (fun x => match arg x with
          | none => Except.ok (mk x (.bool true))
          | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload))).map (fin r)) with
      | error c =>
        have ⟨hc,hrt⟩ := (htail c).mp hrest; subst hc
        have hrhs : rowsHaveValErr (fs.map Field.name) (ops.filterMap arg) (r::rs) = true := by
          unfold rowsHaveValErr at hrt ⊢; rw [List.any_cons,hrt]; simp
        simp only [hrhs,Except.map,bind,Except.bind,and_true,Except.error.injEq]; exact eq_comm
      | ok _ =>
        have hnrt : rowsHaveValErr (fs.map Field.name) (ops.filterMap arg) rs = false := by
          cases h : rowsHaveValErr (fs.map Field.name) (ops.filterMap arg) rs with
          | false => rfl
          | true => have := (htail .validation).mpr ⟨rfl,h⟩; rw [hrest] at this; cases this
        have hrhs : rowsHaveValErr (fs.map Field.name) (ops.filterMap arg) (r::rs) = false := by
          unfold rowsHaveValErr at hnrt ⊢; rw [List.any_cons,hnev,hnrt]; rfl
        simp [hrhs,Except.map,bind,Except.bind,pure,Except.pure]

private theorem mapM_row_ordered_err_iff {α β : Type} {fs : List Field} {r₁ r₂ : List Value}
    {ops : List α} {arg : α → Option Expr} {mk : α → Payload → β}
    (h₁ : aligned fs r₁) (h₂ : aligned fs r₂)
    (hp : projRow trustLevel fs r₁ = projRow trustLevel fs r₂)
    (hvalid : ∀ x ∈ ops, ∀ e, arg x = some e →
      validExpr fs e = true ∧ (!(exprUnvalidatedFail e).1 || (exprUnvalidatedFail e).2 == .trusted) = true)
    (htr : rowExprTrace (fs.map Field.name) (ops.filterMap arg) r₁ =
      rowExprTrace (fs.map Field.name) (ops.filterMap arg) r₂) :
    ∀ code, ops.mapM (fun x => match arg x with
        | none => Except.ok (mk x (.bool true))
        | some e => (evalExpr ((fs.map Field.name).zip r₁) e).map (fun (v : Value) => mk x v.payload)) = .error code ↔
      ops.mapM (fun x => match arg x with
        | none => Except.ok (mk x (.bool true))
        | some e => (evalExpr ((fs.map Field.name).zip r₂) e).map (fun (v : Value) => mk x v.payload)) = .error code := by
  induction ops with
  | nil => intro code; simp [pure,Except.pure]
  | cons x xs ih =>
    intro code
    rw [List.mapM_cons,List.mapM_cons]
    cases harg : arg x with
    | none =>
      simp only [List.filterMap_cons,harg] at htr
      have htl := ih (fun y hy => hvalid y (List.mem_cons_of_mem _ hy)) htr
      cases hm₁ : xs.mapM (fun y => match arg y with
          | none => Except.ok (mk y (.bool true))
          | some e => (evalExpr ((fs.map Field.name).zip r₁) e).map (fun (v : Value) => mk y v.payload)) with
      | error c => rw [(htl c).mp hm₁]
      | ok _ =>
        cases hm₂ : xs.mapM (fun y => match arg y with
            | none => Except.ok (mk y (.bool true))
            | some e => (evalExpr ((fs.map Field.name).zip r₂) e).map (fun (v : Value) => mk y v.payload)) with
        | error c => have := (htl c).mpr hm₂; rw [hm₁] at this; cases this
        | ok _ => simp [bind,Except.bind,pure,Except.pure]
    | some e =>
      simp only [rowExprTrace,List.filterMap_cons,harg,List.map_cons,List.cons.injEq] at htr
      obtain ⟨hv,hok⟩ := hvalid x List.mem_cons_self e harg
      have hhead := evalExpr_control_err_iff h₁ h₂ hp hv htr.1 hok
      have htl := ih (fun y hy => hvalid y (List.mem_cons_of_mem _ hy)) htr.2
      dsimp only
      cases he₁ : evalExpr ((fs.map Field.name).zip r₁) e with
      | error c => rw [(hhead c).mp he₁]; simp [Except.map,bind,Except.bind]
      | ok _ =>
        cases he₂ : evalExpr ((fs.map Field.name).zip r₂) e with
        | error c => have := (hhead c).mpr he₂; rw [he₁] at this; cases this
        | ok _ =>
          cases hm₁ : xs.mapM (fun y => match arg y with
              | none => Except.ok (mk y (.bool true))
              | some e => (evalExpr ((fs.map Field.name).zip r₁) e).map (fun (v : Value) => mk y v.payload)) with
          | error c => rw [(htl c).mp hm₁]; simp [Except.map,bind,Except.bind]
          | ok _ =>
            cases hm₂ : xs.mapM (fun y => match arg y with
                | none => Except.ok (mk y (.bool true))
                | some e => (evalExpr ((fs.map Field.name).zip r₂) e).map (fun (v : Value) => mk y v.payload)) with
            | error c => have := (htl c).mpr hm₂; rw [hm₁] at this; cases this
            | ok _ => simp [Except.map,bind,Except.bind,pure,Except.pure]

theorem mapM_rows_ordered_err_iff {α β γ : Type} {fs : List Field} {r₁ r₂ : Rows}
    {ops : List α} {arg : α → Option Expr} {mk : α → Payload → β} {fin : List Value → List β → γ}
    (h₁ : ∀ r ∈ r₁, aligned fs r) (h₂ : ∀ r ∈ r₂, aligned fs r)
    (hp : r₁.map (projRow trustLevel fs) = r₂.map (projRow trustLevel fs))
    (hvalid : ∀ x ∈ ops, ∀ e, arg x = some e →
      validExpr fs e = true ∧ (!(exprUnvalidatedFail e).1 || (exprUnvalidatedFail e).2 == .trusted) = true)
    (htr : r₁.map (rowExprTrace (fs.map Field.name) (ops.filterMap arg)) =
      r₂.map (rowExprTrace (fs.map Field.name) (ops.filterMap arg))) :
    ∀ code, r₁.mapM (fun r => (ops.mapM (fun x => match arg x with
        | none => Except.ok (mk x (.bool true))
        | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload))).map (fin r)) = .error code ↔
      r₂.mapM (fun r => (ops.mapM (fun x => match arg x with
        | none => Except.ok (mk x (.bool true))
        | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload))).map (fin r)) = .error code := by
  induction r₁ generalizing r₂ with
  | nil => intro code; cases r₂ with | nil => simp | cons _ _ => simp at hp
  | cons u us ih =>
    intro code
    cases r₂ with
    | nil => simp at hp
    | cons v vs =>
      simp only [List.map_cons,List.cons.injEq] at hp htr
      have hhead := mapM_row_ordered_err_iff (mk := mk)
        (h₁ u List.mem_cons_self) (h₂ v List.mem_cons_self) hp.1 hvalid htr.1
      have htl := ih (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) hp.2 htr.2
      rw [List.mapM_cons,List.mapM_cons]
      cases hm₁ : ops.mapM (fun x => match arg x with
          | none => Except.ok (mk x (.bool true))
          | some e => (evalExpr ((fs.map Field.name).zip u) e).map (fun (v : Value) => mk x v.payload)) with
      | error c => rw [(hhead c).mp hm₁]; rfl
      | ok _ =>
        cases hm₂ : ops.mapM (fun x => match arg x with
            | none => Except.ok (mk x (.bool true))
            | some e => (evalExpr ((fs.map Field.name).zip v) e).map (fun (v : Value) => mk x v.payload)) with
        | error c => have := (hhead c).mpr hm₂; rw [hm₁] at this; cases this
        | ok _ =>
          cases hr₁ : us.mapM (fun r => (ops.mapM (fun x => match arg x with
              | none => Except.ok (mk x (.bool true))
              | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload))).map (fin r)) with
          | error c => rw [(htl c).mp hr₁]; rfl
          | ok _ =>
            cases hr₂ : vs.mapM (fun r => (ops.mapM (fun x => match arg x with
                | none => Except.ok (mk x (.bool true))
                | some e => (evalExpr ((fs.map Field.name).zip r) e).map (fun (v : Value) => mk x v.payload))).map (fin r)) with
            | error c => have := (htl c).mpr hr₂; rw [hr₁] at this; cases this
            | ok _ => simp [Except.map,bind,Except.bind,pure,Except.pure]

theorem project_trusted_eq {t : TableTy} {ns : List String} {r₁ r₂ : List Value}
    (ht₁ : aligned t.fields r₁) (ht₂ : aligned t.fields r₂)
    (hl : labelTrusted (t.labels ns) = true)
    (hp : projRow trustLevel t.fields r₁ = projRow trustLevel t.fields r₂) :
    project t.names ns r₁ = project t.names ns r₂ := by
  cases hlb : t.labels ns with
  | error _ => simp [labelTrusted,hlb] at hl
  | ok kl =>
    simp only [labelTrusted,hlb,beq_iff_eq] at hl
    exact projRow_project trustLevel hlb (by simp [trustLevel,hl]) ht₁.1 ht₂.1 hp

theorem rowOrder_trusted_eq {t : TableTy} {os : List Order} {a₁ a₂ b₁ b₂ : List Value}
    (ha₁ : aligned t.fields a₁) (ha₂ : aligned t.fields a₂)
    (hb₁ : aligned t.fields b₁) (hb₂ : aligned t.fields b₂)
    (hl : labelTrusted (t.labels (os.map Order.name)) = true)
    (hpa : projRow trustLevel t.fields a₁ = projRow trustLevel t.fields a₂)
    (hpb : projRow trustLevel t.fields b₁ = projRow trustLevel t.fields b₂) :
    rowOrder t.names a₁ b₁ os = rowOrder t.names a₂ b₂ os := by
  cases hlb : t.labels (os.map Order.name) with
  | error _ => simp [labelTrusted,hlb] at hl
  | ok ol =>
    simp only [labelTrusted,hlb,beq_iff_eq] at hl
    exact projRow_rowOrder trustLevel hlb (by simp [trustLevel,hl]) ha₁.1 ha₂.1 hb₁.1 hb₂.1 hpa hpb

theorem summarize_allMinMax_ok {t : TableTy} {ns : List String} {aggs : List NamedAgg}
    {rows : Rows} {args : List (List Payload)}
    (hmm : ∀ x ∈ aggs, match x.2 with | .min _ | .max _ => true | _ => false) :
    ∃ out, ((partitions t.names ns rows).mapM fun (pair : List Value × Rows) => do
      let group := (rows.zip args).filter (fun (p : List Value × List Payload) => project t.names ns p.1 == pair.1)
      return pair.1 ++ (← aggs.zipIdx.mapM (summaryValue (group.map Prod.snd)))) = .ok out := by
  apply mapM_ok_of_forall
  intro pair _
  have hsv : ∃ vs, aggs.zipIdx.mapM (summaryValue (((rows.zip args).filter fun (p : List Value × List Payload) =>
      project t.names ns p.1 == pair.1).map Prod.snd)) = .ok vs := by
    apply mapM_ok_of_forall
    intro entry hentry
    obtain ⟨m,hm,hget⟩ := List.getElem_of_mem hentry
    rw [List.getElem_zipIdx] at hget
    have hm' : m < aggs.length := by simpa using hm
    have hmem : entry.1 ∈ aggs := by rw [← hget]; exact List.getElem_mem hm'
    have hma := hmm entry.1 hmem
    rcases entry with ⟨⟨nm,a⟩,idx⟩
    cases a with
    | min _ => exact ⟨_,rfl⟩
    | max _ => exact ⟨_,rfl⟩
    | _ => simp at hma
  obtain ⟨vs,hvs⟩ := hsv
  exact ⟨pair.1 ++ vs,by simp [hvs]; rfl⟩

theorem window_allLagLead_ok {t : TableTy} {ns : List String} {os : List Order}
    {ws : List NamedWin} {rows : Rows} {args : List (List Payload)}
    (hll : ∀ x ∈ ws, match x.2 with | .lag _ | .lead _ => true | _ => false) :
    ∃ out, (rows.zipIdx.mapM fun (pair : List Value × Nat) => do
      let sorted := windowOrder t ns os rows pair.1
      let k := sorted.findIdx (fun (x : List Value × Nat) => x.2 == pair.2)
      let rank := sorted.findIdx fun (x : List Value × Nat) => rowOrder t.names x.1 pair.1 os == Ordering.eq
      let ordered := sorted.filterMap fun (x : List Value × Nat) => args[x.2]?
      return pair.1 ++ (← ws.zipIdx.mapM (windowValue ordered k rank))) = .ok out := by
  apply mapM_ok_of_forall
  intro pair _
  let sorted := windowOrder t ns os rows pair.1
  let k := sorted.findIdx (fun (x : List Value × Nat) => x.2 == pair.2)
  let rank := sorted.findIdx fun (x : List Value × Nat) => rowOrder t.names x.1 pair.1 os == Ordering.eq
  let ordered := sorted.filterMap fun (x : List Value × Nat) => args[x.2]?
  have hwv : ∃ vs, ws.zipIdx.mapM (windowValue ordered k rank) = .ok vs := by
    apply mapM_ok_of_forall
    intro entry hentry
    obtain ⟨m,hm,hget⟩ := List.getElem_of_mem hentry
    rw [List.getElem_zipIdx] at hget
    have hm' : m < ws.length := by simpa using hm
    have hmem : entry.1 ∈ ws := by rw [← hget]; exact List.getElem_mem hm'
    have hmw := hll entry.1 hmem
    rcases entry with ⟨⟨nm,w⟩,idx⟩
    cases w with
    | lag _ => exact ⟨_,rfl⟩
    | lead _ => exact ⟨_,rfl⟩
    | _ => simp at hmw
  obtain ⟨vs,hvs⟩ := hwv
  exact ⟨pair.1 ++ vs,by dsimp only; rw [hvs]; rfl⟩

theorem list_mapM_err_iff {α β : Type} {xs ys : List α} {f : α → Except Code β} {g : α → Except Code β}
    (hlen : xs.length = ys.length)
    (hstep : ∀ k (h1 : k < xs.length) (h2 : k < ys.length) code,
      f (xs[k]'h1) = .error code ↔ g (ys[k]'h2) = .error code) :
    ∀ code, xs.mapM f = .error code ↔ ys.mapM g = .error code := by
  induction xs generalizing ys with
  | nil => intro code; cases ys with | nil => simp | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro code
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := hstep 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      have htl := ih (by simpa using hlen) fun k h1 h2 =>
        hstep (k+1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      rw [List.mapM_cons,List.mapM_cons]
      cases hf : f x with
      | error c => rw [(h0 c).mp hf]; simp [bind,Except.bind]
      | ok _ =>
        cases hg : g y with
        | error c => have := (h0 c).mpr hg; rw [hf] at this; cases this
        | ok _ =>
          cases hfx : xs.mapM f with
          | error c => rw [(htl c).mp hfx]; rfl
          | ok _ =>
            cases hgy : ys.mapM g with
            | error c => have := (htl c).mpr hgy; rw [hfx] at this; cases this
            | ok _ => simp [bind,Except.bind,pure,Except.pure]

theorem zipIdx_filter_map_snd {r₁ r₂ : Rows} {p₁ p₂ : List Value → Bool}
    (hlen : r₁.length = r₂.length)
    (hp : ∀ k (h1 : k < r₁.length) (h2 : k < r₂.length), p₁ (r₁[k]'h1) = p₂ (r₂[k]'h2)) :
    (r₁.zipIdx.filter fun (x,_) => p₁ x).map Prod.snd =
      (r₂.zipIdx.filter fun (x,_) => p₂ x).map Prod.snd := by
  have aux : ∀ (k : Nat) (xs ys : Rows), xs.length = ys.length →
      (∀ m (h1 : m < xs.length) (h2 : m < ys.length), p₁ (xs[m]'h1) = p₂ (ys[m]'h2)) →
      (xs.zipIdx k |>.filter fun (x,_) => p₁ x).map Prod.snd =
        (ys.zipIdx k |>.filter fun (x,_) => p₂ x).map Prod.snd := by
    intro k xs
    induction xs generalizing k with
    | nil => intro ys hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
    | cons x xs ih =>
      intro ys hl hpe
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        have h0 := hpe 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at h0
        have htl := ih (k+1) ys (by simpa using hl) fun m h1 h2 =>
          hpe (m+1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        simp only [List.zipIdx_cons,List.filter_cons,h0]
        cases p₂ y
        · exact htl
        · exact congrArg (k :: ·) htl
  exact aux 0 r₁ r₂ hlen hp

theorem windowOrder_snd_eq {t : TableTy} {ns : List String} {os : List Order}
    {r₁ r₂ : Rows} {k : Nat} (hk1 : k < r₁.length) (hk2 : k < r₂.length)
    (ht₁ : typedBag t r₁) (ht₂ : typedBag t r₂)
    (hns : labelTrusted (t.labels ns) = true)
    (hos : labelTrusted (t.labels (os.map Order.name)) = true)
    (hp : r₁.map (projRow trustLevel t.fields) = r₂.map (projRow trustLevel t.fields)) :
    (windowOrder t ns os r₁ (r₁[k]'hk1)).map Prod.snd =
      (windowOrder t ns os r₂ (r₂[k]'hk2)).map Prod.snd := by
  have hlen : r₁.length = r₂.length := by
    have := congrArg List.length hp; simpa using this
  have hpk : ∀ m (h1 : m < r₁.length) (h2 : m < r₂.length),
      projRow trustLevel t.fields (r₁[m]'h1) = projRow trustLevel t.fields (r₂[m]'h2) := by
    intro m h1 h2; have := congrArg (·[m]?) hp; simp [h1,h2] at this; exact this
  have hflt : (r₁.zipIdx.filter fun (x,_) => project t.names ns x == project t.names ns (r₁[k]'hk1)).map Prod.snd =
      (r₂.zipIdx.filter fun (x,_) => project t.names ns x == project t.names ns (r₂[k]'hk2)).map Prod.snd := by
    exact zipIdx_filter_map_snd (p₁ := fun x => project t.names ns x == project t.names ns (r₁[k]'hk1))
      (p₂ := fun x => project t.names ns x == project t.names ns (r₂[k]'hk2)) hlen fun m h1 h2 => by
      rw [project_trusted_eq (ht₁.2 _ (List.getElem_mem h1)) (ht₂.2 _ (List.getElem_mem h2)) hns (hpk m h1 h2),
        project_trusted_eq (ht₁.2 _ (List.getElem_mem hk1)) (ht₂.2 _ (List.getElem_mem hk2)) hns (hpk k hk1 hk2)]
  have hmem₁ : ∀ p ∈ r₁.zipIdx.filter (fun (x,_) => project t.names ns x == project t.names ns (r₁[k]'hk1)),
      ∃ h : p.2 < r₁.length, p.1 = r₁[p.2]'h := by
    intro p hp'
    obtain ⟨m,hm,hget⟩ := List.getElem_of_mem (List.mem_filter.mp hp').1
    rw [List.getElem_zipIdx] at hget; simp only [Nat.zero_add] at hget
    have hm' : m < r₁.length := by simpa using hm
    rcases p with ⟨pv,pi⟩; simp only [Prod.mk.injEq] at hget
    obtain ⟨h1,rfl⟩ := hget; exact ⟨hm',h1.symm⟩
  have hmem₂ : ∀ p ∈ r₂.zipIdx.filter (fun (x,_) => project t.names ns x == project t.names ns (r₂[k]'hk2)),
      ∃ h : p.2 < r₂.length, p.1 = r₂[p.2]'h := by
    intro p hp'
    obtain ⟨m,hm,hget⟩ := List.getElem_of_mem (List.mem_filter.mp hp').1
    rw [List.getElem_zipIdx] at hget; simp only [Nat.zero_add] at hget
    have hm' : m < r₂.length := by simpa using hm
    rcases p with ⟨pv,pi⟩; simp only [Prod.mk.injEq] at hget
    obtain ⟨h1,rfl⟩ := hget; exact ⟨hm',h1.symm⟩
  unfold windowOrder
  exact mergeSort_map_eq Prod.snd _ _ _ _ hflt fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h1 h2 => by
    obtain ⟨ia,ha⟩ := hmem₁ a₁ ha₁; obtain ⟨ia',ha'⟩ := hmem₂ a₂ ha₂
    obtain ⟨ib,hb⟩ := hmem₁ b₁ hb₁; obtain ⟨ib',hb'⟩ := hmem₂ b₂ hb₂
    have ha12 : r₁[a₁.2]'ia = r₁[a₂.2]'(h1 ▸ ia) := by congr 1
    have hb12 : r₁[b₁.2]'ib = r₁[b₂.2]'(h2 ▸ ib) := by congr 1
    have hpa : projRow trustLevel t.fields a₁.1 = projRow trustLevel t.fields a₂.1 := by
      rw [ha,ha',ha12]; exact hpk a₂.2 (h1 ▸ ia) ia'
    have hpb : projRow trustLevel t.fields b₁.1 = projRow trustLevel t.fields b₂.1 := by
      rw [hb,hb',hb12]; exact hpk b₂.2 (h2 ▸ ib) ib'
    rw [rowOrder_trusted_eq (ha ▸ ht₁.2 _ (List.getElem_mem ia)) (ha' ▸ ht₂.2 _ (List.getElem_mem ia'))
      (hb ▸ ht₁.2 _ (List.getElem_mem ib)) (hb' ▸ ht₂.2 _ (List.getElem_mem ib')) hos hpa hpb]

theorem zip_lookup_val {fs : List Field} {r₁ r₂ : List Value} {f : Field}
    (hnd : (fs.map Field.name).Nodup) (hf : f ∈ fs) (hft : f.label.trust = .trusted)
    (hl₁ : r₁.length = fs.length) (hl₂ : r₂.length = fs.length)
    (hp : projRow trustLevel fs r₁ = projRow trustLevel fs r₂) :
    ((fs.map Field.name).zip r₁).lookup f.name = ((fs.map Field.name).zip r₂).lookup f.name :=
  projRow_lookup trustLevel hl₁ hl₂ hp (lookup_find_nodup hnd hf) (by simp [trustLevel,hft])

end DanaCore
