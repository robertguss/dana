import DanaCore.IntegrityStep
import DanaCore.PlanNIAgg
import DanaCore.ConfHelpers

namespace DanaCore

abbrev ExprValEvents := List (List Nat × Except Code String)

def opExprs : Op → List Expr
  | .where _ e => [e]
  | .derive _ xs => xs.map Prod.snd
  | .summarize _ _ aggs => aggs.filterMap fun (_,a) => a.arg
  | .window _ _ _ ws => ws.filterMap fun (_,w) => w.arg
  | _ => []

def opExprParent : Op → Option Nat
  | .where j _ | .derive j _ | .summarize j _ _ | .window j _ _ _ => some j
  | _ => none

def rowExprTrace (names : List String) (es : List Expr) (r : List Value) : List ExprValEvents :=
  es.map fun e => exprValidations [] (names.zip r) e

def eventsHaveValErr (ev : ExprValEvents) : Bool :=
  ev.any fun pair => match pair.2 with | .error .validation => true | _ => false

def rowsHaveValErr (names : List String) (es : List Expr) (rows : Rows) : Bool :=
  rows.any fun r => es.any fun e => eventsHaveValErr (exprValidations [] (names.zip r) e)

inductive PlanValTrace where
  | none
  | ordered (rows : List (List ExprValEvents))
  | unordered (bag : Quot (@List.Perm (List Value × List ExprValEvents)))
  | failOnly (hasValErr : Bool)

def planValTrace (p : Program) (q : Plan) (bags : Array Rows) : PlanValTrace :=
  match opExprParent q.op with
  | none => .none
  | some j =>
    match p.plans[j]?,bags[j]? with
    | some prev,some rows =>
      let es := opExprs q.op
      if prev.ty.membership.trust == .untrusted then
        .failOnly (rowsHaveValErr prev.ty.names es rows)
      else if prev.ty.order.trust == .trusted then
        .ordered (rows.map (rowExprTrace prev.ty.names es))
      else
        .unordered (Quot.mk _ (rows.map fun r => (projRow trustLevel prev.ty.fields r,rowExprTrace prev.ty.names es r)))
    | _,_ => .none

theorem trustLevel_clear (l : Label) (ts : TagSet) :
    trustLevel.keep (l.clear ts) = trustLevel.keep l := by
  cases l; simp [Label.clear,trustLevel]

theorem projTable_congr_trust {t₁ t₂ : TableTy} {a b : Rows}
    (hm : t₁.membership.trust = t₂.membership.trust)
    (ho : t₁.order.trust = t₂.order.trust)
    (hl : t₁.fields.length = t₂.fields.length)
    (hlab : ∀ pair ∈ t₁.fields.zip t₂.fields, pair.1.label.trust = pair.2.label.trust)
    (h : projTable trustLevel t₂ a b) : projTable trustLevel t₁ a b := by
  have hrow : projRow trustLevel t₁.fields = projRow trustLevel t₂.fields := funext fun r =>
    projRow_congr_labels trustLevel hl fun pair hp => by simp [trustLevel,hlab pair hp]
  unfold projTable at h ⊢
  rw [hrow]
  intro h1
  have h2 : trustLevel.keep t₂.membership = true := by simpa [trustLevel,hm] using h1
  have h' := h h2
  have ho_eq : trustLevel.keep t₁.order = trustLevel.keep t₂.order := by simp [trustLevel,ho]
  rwa [ho_eq]

theorem all_trusted_eq {t : TableTy} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hall : t.all.trust = .trusted)
    (h : projTable trustLevel t a b) : a = b := by
  have hparts : t.membership.trust = .trusted ∧ t.order.trust = .trusted ∧
      ∀ f ∈ t.fields, f.label.trust = .trusted := by
    unfold TableTy.all TableTy.axes at hall
    have fold_tr : ∀ (fs : List Field) (acc : Label),
        (fs.foldl (fun l f => l.join f.label) acc).trust = .trusted →
        acc.trust = .trusted ∧ ∀ f ∈ fs, f.label.trust = .trusted := by
      intro fs
      induction fs with
      | nil => intro acc ha; exact ⟨ha,fun _ hc => by cases hc⟩
      | cons f rest ih =>
        intro acc ha
        simp only [List.foldl_cons] at ha
        obtain ⟨h1,h2⟩ := ih _ ha
        rw [trust_join_eq] at h1
        exact ⟨h1.1,fun x hx => by rcases List.mem_cons.mp hx with rfl|ht; exact h1.2; exact h2 x ht⟩
    obtain ⟨hax,hfs⟩ := fold_tr t.fields (t.membership.join t.order) hall
    obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
    exact ⟨hm,ho,hfs⟩
  have h1 := h (by simp [trustLevel,hparts.1])
  have hko : trustLevel.keep t.order = true := by simp [trustLevel,hparts.2.1]
  simp only [hko,↓reduceIte] at h1
  have ha : a.map (projRow trustLevel t.fields) = a := by
    simpa [List.map_id] using List.map_congr_left (l := a)
      (f := projRow trustLevel t.fields) (g := id) fun r hr =>
        projRow_full trustLevel (ht₁.2 r hr).1 fun f hf => by simp [trustLevel,hparts.2.2 f hf]
  have hb : b.map (projRow trustLevel t.fields) = b := by
    simpa [List.map_id] using List.map_congr_left (l := b)
      (f := projRow trustLevel t.fields) (g := id) fun r hr =>
        projRow_full trustLevel (ht₂.2 r hr).1 fun f hf => by simp [trustLevel,hparts.2.2 f hf]
  rw [ha,hb] at h1; exact h1

theorem projRow_drawRows {t : TableTy} {a b : Rows}
    (heq : a.map (projRow trustLevel t.fields) = b.map (projRow trustLevel t.fields)) (idxs : List Nat) :
    (idxs.filterMap fun k => a[k]?).map (projRow trustLevel t.fields) =
    (idxs.filterMap fun k => b[k]?).map (projRow trustLevel t.fields) := by
  induction idxs with
  | nil => rfl
  | cons k ks ih =>
    have hget : a[k]?.map (projRow trustLevel t.fields) = b[k]?.map (projRow trustLevel t.fields) := by
      rw [← List.getElem?_map,← List.getElem?_map,heq]
    simp only [List.filterMap_cons]
    cases ha : a[k]? with
    | none =>
      rw [ha] at hget
      cases hb : b[k]? with
      | none => exact ih
      | some vb => rw [hb] at hget; cases hget
    | some va =>
      rw [ha] at hget
      cases hb : b[k]? with
      | none => rw [hb] at hget; cases hget
      | some vb =>
        rw [hb] at hget; injection hget with hv
        simp only [List.map_cons,hv,ih]

theorem filterMap_perm_range {α : Type} (xs : List α) (perm : List Nat)
    (hs : perm.mergeSort (· ≤ ·) = List.range xs.length) :
    (perm.filterMap fun k => xs[k]?).Perm xs := by
  have hp : perm.Perm (List.range xs.length) := by
    have := List.mergeSort_perm perm (· ≤ ·)
    rw [hs] at this; exact this.symm
  have hmap : (perm.filterMap fun k => xs[k]?).Perm ((List.range xs.length).filterMap fun k => xs[k]?) :=
    hp.filterMap _
  have hrange : (List.range xs.length).filterMap (fun k => xs[k]?) = xs := by
    have aux : ∀ (n : Nat) (ys : List α), n ≤ ys.length →
        (List.range n).filterMap (fun k => ys[k]?) = ys.take n := by
      intro n ys hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ,List.filterMap_append,ih (by omega),List.filterMap_cons,List.filterMap_nil,
          List.getElem?_eq_getElem (by omega),List.take_succ_eq_append_getElem (by omega)]
    simpa using aux xs.length xs (Nat.le_refl _)
  rwa [hrange] at hmap

theorem whereRows_trust_perm {t : TableTy} {e : Expr} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hval : validExpr t.fields e = true) (htr : e.label.trust = .trusted)
    (hp : (a.map fun r => (projRow trustLevel t.fields r,rowExprTrace t.names [e] r)).Perm
          (b.map fun r => (projRow trustLevel t.fields r,rowExprTrace t.names [e] r)))
    (ev₁ : whereRows t.names e a = .ok r₁) (ev₂ : whereRows t.names e b = .ok r₂) :
    (r₁.map (projRow trustLevel t.fields)).Perm (r₂.map (projRow trustLevel t.fields)) := by
  have hfilt : ∀ (rs out : Rows), whereRows t.names e rs = .ok out →
      out = rs.filter (fun r => match evalExpr (t.names.zip r) e with | .ok v => v.payload == .bool true | _ => false) ∧
      ∀ r ∈ rs, ∃ v, evalExpr (t.names.zip r) e = .ok v := by
    intro rs
    induction rs with
    | nil => intro out h; unfold whereRows at h; cases h; exact ⟨rfl,fun _ hc => by cases hc⟩
    | cons x xs ih =>
      intro out h
      unfold whereRows at h
      cases he : evalExpr (t.names.zip x) e with
      | error _ => rw [he] at h; cases h
      | ok v =>
        rw [he] at h
        cases hrest : whereRows t.names e xs with
        | error _ => rw [hrest] at h; cases h
        | ok rest =>
          rw [hrest] at h; cases h
          obtain ⟨hrest_eq,hall⟩ := ih rest hrest
          refine ⟨?_,fun r hr => by rcases List.mem_cons.mp hr with rfl|ht; exact ⟨v,he⟩; exact hall r ht⟩
          simp only [List.filter_cons,he,hrest_eq]
  obtain ⟨hf₁,hok₁⟩ := hfilt a r₁ ev₁
  obtain ⟨hf₂,hok₂⟩ := hfilt b r₂ ev₂
  rw [hf₁,hf₂]
  have hsub := filter_perm_of_agree
    (f := fun r => (projRow trustLevel t.fields r,rowExprTrace t.names [e] r))
    (g := fun r => (projRow trustLevel t.fields r,rowExprTrace t.names [e] r))
    (p := fun r => match evalExpr (t.names.zip r) e with | .ok v => v.payload == .bool true | _ => false)
    (q := fun r => match evalExpr (t.names.zip r) e with | .ok v => v.payload == .bool true | _ => false)
    hp
    (fun x hx y hy heq => by
      obtain ⟨hpr,htrc⟩ := Prod.mk.inj heq
      simp only [rowExprTrace,List.map_cons,List.map_nil,List.cons.injEq] at htrc
      obtain ⟨v₁,hv₁⟩ := hok₁ x hx
      obtain ⟨v₂,hv₂⟩ := hok₂ y hy
      have veq := (expr_ni_trust (ht₁.2 x hx) (ht₂.2 y hy) hpr hval htrc.1).1 htr v₁ v₂ hv₁ hv₂
      rw [hv₁,hv₂,veq])
  simpa [List.map_map,Function.comp_def] using hsub.map Prod.fst

theorem derive_trust_perm {t out : TableTy} {xs : List NamedExpr} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hval : ∀ pair ∈ xs, validExpr t.fields pair.2 = true)
    (hfields : ∀ f ∈ out.fields,
      match xs.lookup f.name with
      | none => t.fields.find? (·.name == f.name) = some f
      | some e =>
        (identityAssignment f.name e = true → ∃ old, t.fields.find? (·.name == f.name) = some old ∧ old.label = f.label) ∧
        (identityAssignment f.name e = false → f.label = e.label))
    (hp : (a.map fun r => (projRow trustLevel t.fields r,rowExprTrace t.names (xs.map Prod.snd) r)).Perm
          (b.map fun r => (projRow trustLevel t.fields r,rowExprTrace t.names (xs.map Prod.snd) r)))
    (ev₁ : a.mapM (fun r => do
        let original := t.names.zip r
        let updates ← xs.mapM fun pair : NamedExpr => do return (pair.1,← evalExpr original pair.2)
        return out.names.filterMap fun n => (updates ++ original).lookup n) = .ok r₁)
    (ev₂ : b.mapM (fun r => do
        let original := t.names.zip r
        let updates ← xs.mapM fun pair : NamedExpr => do return (pair.1,← evalExpr original pair.2)
        return out.names.filterMap fun n => (updates ++ original).lookup n) = .ok r₂) :
    (r₁.map (projRow trustLevel out.fields)).Perm (r₂.map (projRow trustLevel out.fields)) := by
  have hrow_eq : ∀ r : List Value,
      (do
        let original := t.names.zip r
        let updates ← xs.mapM fun pair : NamedExpr => do return (pair.1,← evalExpr original pair.2)
        return out.names.filterMap fun n => (updates ++ original).lookup n) =
      (xs.mapM fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)).map
        (fun ups => out.names.filterMap fun n => (ups ++ t.names.zip r).lookup n) := by
    intro r
    have hfn : (fun p : NamedExpr => do return (p.1,← evalExpr (t.names.zip r) p.2)) =
        (fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)) := by
      funext pair; cases evalExpr (t.names.zip r) pair.2 <;> rfl
    change (xs.mapM (fun p : NamedExpr => do return (p.1,← evalExpr (t.names.zip r) p.2)) >>= _) = _
    rw [hfn]
    cases xs.mapM (fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)) <;> rfl
  simp only [hrow_eq] at ev₁ ev₂
  let stepFn : List Value → Except Code (List Value) := fun r =>
    (xs.mapM fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)).map
      (fun ups => out.names.filterMap fun n => (ups ++ t.names.zip r).lookup n)
  let getOut : List Value → List Value := fun r => match stepFn r with | .ok v => v | .error _ => []
  have hmap_eq : ∀ (rs out' : Rows), rs.mapM stepFn = .ok out' →
      out' = rs.map getOut ∧ ∀ r ∈ rs, stepFn r = .ok (getOut r) := by
    intro rs
    induction rs with
    | nil => intro out' h; simp [Pure.pure,Except.pure] at h; subst h; exact ⟨rfl,fun _ hc => by cases hc⟩
    | cons x rest ih =>
      intro out' h
      rw [List.mapM_cons] at h
      obtain ⟨v,hv,h⟩ := ok_bind h
      obtain ⟨vs,hvs,h⟩ := ok_bind h
      cases h
      obtain ⟨heq,hall⟩ := ih vs hvs
      have hgx : getOut x = v := by simp [getOut,hv]
      exact ⟨by simp [hgx,heq],fun r hr => by rcases List.mem_cons.mp hr with rfl|ht; exact hgx ▸ hv; exact hall r ht⟩
  obtain ⟨hr₁,hs₁⟩ := hmap_eq a r₁ ev₁
  obtain ⟨hr₂,hs₂⟩ := hmap_eq b r₂ ev₂
  rw [hr₁,hr₂,List.map_map,List.map_map]
  have hag : ∀ x ∈ a, ∀ y ∈ b,
      (projRow trustLevel t.fields x,rowExprTrace t.names (xs.map Prod.snd) x) =
      (projRow trustLevel t.fields y,rowExprTrace t.names (xs.map Prod.snd) y) →
      projRow trustLevel out.fields (getOut x) = projRow trustLevel out.fields (getOut y) := by
    intro x hx y hy heq
    obtain ⟨hpr,htrc⟩ := Prod.mk.inj heq
    have hval_e : ∀ n e, xs.lookup n = some e → trustLevel.keep e.label = true →
        ∀ v₁ v₂, evalExpr (t.names.zip x) e = .ok v₁ → evalExpr (t.names.zip y) e = .ok v₂ → v₁ = v₂ := by
      intro n e hlk hke v₁ v₂ he₁ he₂
      have hmem : (n,e) ∈ xs := by
        have aux_lk : ∀ (ps : List NamedExpr), ps.lookup n = some e → (n,e) ∈ ps := by
          intro ps
          induction ps with
          | nil => intro h; simp at h
          | cons hd tl ihl =>
            intro h; unfold List.lookup at h
            cases hbn : (n == hd.1) with
            | true =>
              rw [hbn] at h; injection h with he; subst he
              have hne : n = hd.1 := beq_iff_eq.mp hbn
              rcases hd with ⟨k,v⟩; simp only at hne; subst hne; exact List.mem_cons_self
            | false => rw [hbn] at h; exact List.mem_cons_of_mem _ (ihl h)
        exact aux_lk xs hlk
      obtain ⟨k,hk,hget⟩ := List.mem_iff_getElem.mp hmem
      have htr_e : exprValidations [] (t.names.zip x) e = exprValidations [] (t.names.zip y) e := by
        have := congrArg (·[k]?) htrc
        simp only [rowExprTrace,List.getElem?_map,List.getElem?_eq_getElem hk,hget,Option.map_some] at this
        exact Option.some.inj this
      exact (expr_ni_trust (ht₁.2 x hx) (ht₂.2 y hy) hpr (hval (n,e) hmem) htr_e).1
        (by simpa [trustLevel] using hke) v₁ v₂ he₁ he₂
    exact deriveRow_proj_eq trustLevel (ht₁.2 x hx).1 (ht₂.2 y hy).1 hpr hfields hval_e (hs₁ x hx) (hs₂ y hy)
  exact map_perm_of_agree
    (fun r => (projRow trustLevel t.fields r,rowExprTrace t.names (xs.map Prod.snd) r))
    (fun r => (projRow trustLevel t.fields r,rowExprTrace t.names (xs.map Prod.snd) r))
    (fun r => projRow trustLevel out.fields (getOut r))
    (fun r => projRow trustLevel out.fields (getOut r))
    hp hag

theorem pseudo_trust_step {t out : TableTy} {n key : String} {version : Nat}
    {macs : List MacEntry} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hfields : out.fields.length = t.fields.length ∧
      ∀ pair ∈ out.fields.zip t.fields, pair.1.label.trust = pair.2.label.trust)
    (hm : out.membership = t.membership) (ho : out.order = t.order)
    (hprev : projTable trustLevel t a b)
    (ev₁ : a.mapM (fun r => (t.names.zip r).mapM (pseudonymCell macs n key version)) = .ok r₁)
    (ev₂ : b.mapM (fun r => (t.names.zip r).mapM (pseudonymCell macs n key version)) = .ok r₂) :
    projTable trustLevel out r₁ r₂ := by
  have hrow_congr : projRow trustLevel out.fields = projRow trustLevel t.fields := funext fun r =>
    projRow_congr_labels trustLevel hfields.1 fun pair hp => by simp [trustLevel,hfields.2 pair hp]
  let step : List Value → Except Code (List Value) := fun r =>
    (t.names.zip r).mapM (pseudonymCell macs n key version)
  have hproj_step : ∀ (row₁ row₂ o₁ o₂ : List Value),
      row₁.length = t.fields.length → row₂.length = t.fields.length →
      projRow trustLevel t.fields row₁ = projRow trustLevel t.fields row₂ →
      step row₁ = .ok o₁ → step row₂ = .ok o₂ →
      projRow trustLevel t.fields o₁ = projRow trustLevel t.fields o₂ := by
    intro row₁ row₂ o₁ o₂ hl1 hl2 hpr hs1 hs2
    have aux : ∀ (fs : List Field) (v₁ v₂ u₁ u₂ : List Value),
        v₁.length = fs.length → v₂.length = fs.length →
        projRow trustLevel fs v₁ = projRow trustLevel fs v₂ →
        ((fs.map Field.name).zip v₁).mapM (pseudonymCell macs n key version) = .ok u₁ →
        ((fs.map Field.name).zip v₂).mapM (pseudonymCell macs n key version) = .ok u₂ →
        projRow trustLevel fs u₁ = projRow trustLevel fs u₂ := by
      intro fs
      induction fs with
      | nil => intro v₁ v₂ u₁ u₂ h1 h2 _ m1 m2; cases v₁ <;> cases v₂ <;> simp [Pure.pure,Except.pure] at h1 h2 m1 m2; subst m1; subst m2; rfl
      | cons f fs ih =>
        intro v₁ v₂ u₁ u₂ h1 h2 hp m1 m2
        cases v₁ with
        | nil => simp at h1
        | cons x xs =>
          cases v₂ with
          | nil => simp at h2
          | cons y ys =>
            simp only [List.length_cons,Nat.succ.injEq] at h1 h2
            simp only [List.map_cons,List.zip_cons_cons,List.mapM_cons] at m1 m2
            obtain ⟨c₁,hc₁,m1⟩ := ok_bind m1; obtain ⟨cs₁,hcs₁,m1⟩ := ok_bind m1; cases m1
            obtain ⟨c₂,hc₂,m2⟩ := ok_bind m2; obtain ⟨cs₂,hcs₂,m2⟩ := ok_bind m2; cases m2
            simp only [projRow,List.zip_cons_cons,List.filterMap_cons] at hp ⊢
            cases hkf : trustLevel.keep f.label with
            | false =>
              simp only [hkf,Bool.false_eq_true,↓reduceIte] at hp ⊢
              exact ih xs ys cs₁ cs₂ h1 h2 hp hcs₁ hcs₂
            | true =>
              simp only [hkf,↓reduceIte,List.cons.injEq] at hp ⊢
              rw [hp.1] at hc₁; rw [hc₁] at hc₂; cases hc₂
              exact ⟨rfl,ih xs ys cs₁ cs₂ h1 h2 hp.2 hcs₁ hcs₂⟩
    exact aux t.fields row₁ row₂ o₁ o₂ hl1 hl2 hpr hs1 hs2
  unfold projTable at hprev ⊢
  rw [hm,ho,hrow_congr]
  intro hmem
  have hprev := hprev hmem
  cases hord : trustLevel.keep t.order with
  | true =>
    simp only [hord,↓reduceIte] at hprev ⊢
    have aux_ord : ∀ (as bs o₁ o₂ : Rows),
        (∀ r ∈ as, r.length = t.fields.length) → (∀ r ∈ bs, r.length = t.fields.length) →
        as.map (projRow trustLevel t.fields) = bs.map (projRow trustLevel t.fields) →
        as.mapM step = .ok o₁ → bs.mapM step = .ok o₂ →
        o₁.map (projRow trustLevel t.fields) = o₂.map (projRow trustLevel t.fields) := by
      intro as
      induction as with
      | nil => intro bs o₁ o₂ _ _ hp h1 h2; cases bs <;> simp at hp; cases h1; cases h2; rfl
      | cons u us ih =>
        intro bs o₁ o₂ hu hv hp h1 h2
        cases bs with
        | nil => simp at hp
        | cons v vs =>
          simp only [List.map_cons,List.cons.injEq] at hp
          rw [List.mapM_cons] at h1 h2
          obtain ⟨x₁,hx₁,h1⟩ := ok_bind h1; obtain ⟨xs₁,hxs₁,h1⟩ := ok_bind h1; cases h1
          obtain ⟨x₂,hx₂,h2⟩ := ok_bind h2; obtain ⟨xs₂,hxs₂,h2⟩ := ok_bind h2; cases h2
          simp only [List.map_cons,List.cons.injEq]
          exact ⟨hproj_step u v x₁ x₂ (hu u List.mem_cons_self) (hv v List.mem_cons_self) hp.1 hx₁ hx₂,
            ih vs xs₁ xs₂ (fun r hr => hu r (List.mem_cons_of_mem _ hr))
              (fun r hr => hv r (List.mem_cons_of_mem _ hr)) hp.2 hxs₁ hxs₂⟩
    exact aux_ord a b r₁ r₂ (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) hprev ev₁ ev₂
  | false =>
    simp only [hord,Bool.false_eq_true,↓reduceIte] at hprev ⊢
    let getS : List Value → List Value := fun r => match step r with | .ok v => v | .error _ => []
    have hmap_s : ∀ (rs out' : Rows), rs.mapM step = .ok out' →
        out' = rs.map getS ∧ ∀ r ∈ rs, step r = .ok (getS r) := by
      intro rs
      induction rs with
      | nil => intro out' h; simp [Pure.pure,Except.pure] at h; subst h; exact ⟨rfl,fun _ hc => by cases hc⟩
      | cons u us ih =>
        intro out' h; rw [List.mapM_cons] at h
        obtain ⟨v,hv,h⟩ := ok_bind h; obtain ⟨vs,hvs,h⟩ := ok_bind h; cases h
        obtain ⟨heq,hall⟩ := ih vs hvs
        have hgu : getS u = v := by simp [getS,hv]
        exact ⟨by simp [hgu,heq],fun r hr => by rcases List.mem_cons.mp hr with rfl|ht; exact hgu ▸ hv; exact hall r ht⟩
    obtain ⟨hr₁,hs₁⟩ := hmap_s a r₁ ev₁
    obtain ⟨hr₂,hs₂⟩ := hmap_s b r₂ ev₂
    rw [hr₁,hr₂,List.map_map,List.map_map]
    exact map_perm_of_agree (projRow trustLevel t.fields) (projRow trustLevel t.fields)
      (fun r => projRow trustLevel t.fields (getS r)) (fun r => projRow trustLevel t.fields (getS r))
      hprev fun x hx y hy eq => hproj_step x y (getS x) (getS y) (ht₁.2 x hx).1 (ht₂.2 y hy).1 eq (hs₁ x hx) (hs₂ y hy)

theorem suppress_trust_step {p : Program} {ctx : Context} {i j k : Nat}
    {person : String} {drop : Bool} {cols : Option (List String)} {tags : TagSet}
    {qty raw : TableTy} {prev : Plan}
    {bags₁ bags₂ : Array Rows} {out₁ out₂ : Rows}
    (ht₁ : typedBags p bags₁) (ht₂ : typedBags p bags₂)
    (hprev : ∀ m (pr : Plan) r₁ r₂, m < i → p.plans[m]? = some pr →
      bags₁[m]? = some r₁ → bags₂[m]? = some r₂ → projTable trustLevel pr.ty r₁ r₂)
    (hj : j < i) (hpj : p.plans[j]? = some prev)
    (hchk_j : inferPlan p j prev.op (some ctx) = .ok prev.ty)
    (hsup : suppressionType p prev ctx tags ((ctx.coarser.lookup i).getD []) k person drop cols = .ok raw)
    (hfs : qty.fields = raw.fields) (hm : qty.membership = raw.membership) (ho : qty.order = raw.order)
    (ev₁ : suppress p bags₁ j k person drop cols = .ok out₁)
    (ev₂ : suppress p bags₂ j k person drop cols = .ok out₂) :
    projTable trustLevel qty out₁ out₂ := by
  unfold suppress at ev₁ ev₂
  simp only [hpj] at ev₁ ev₂
  cases hsum : prev.op <;> simp only [hsum] at ev₁ ev₂
  all_goals try cases ev₁
  rename_i base ns aggs
  cases hin : p.plans[base]? with
  | none => simp [hin] at ev₁
  | some basePlan =>
    simp only [hin,Option.map_some] at ev₁ ev₂
    have hbase_lt : base < j := by
      obtain ⟨rawj,hrawj,_⟩ := inferPlan_raw_fields hchk_j
      rw [hsum] at hrawj; unfold inferRaw at hrawj
      obtain ⟨_,hpt,_⟩ := ok_bind hrawj
      exact (priorTy_some hpt).1
    cases hbb₁ : bags₁[base]? with
    | none => rw [hbb₁] at ev₁; cases ev₁
    | some base₁ =>
      rw [hbb₁] at ev₁
      cases hbb₂ : bags₂[base]? with
      | none => rw [hbb₂] at ev₂; cases ev₂
      | some base₂ =>
        rw [hbb₂] at ev₂
        cases hbs₁ : bags₁[j]? with
        | none => rw [hbs₁] at ev₁; cases ev₁
        | some sum₁ =>
          rw [hbs₁] at ev₁
          cases hbs₂ : bags₂[j]? with
          | none => rw [hbs₂] at ev₂; cases ev₂
          | some sum₂ =>
            rw [hbs₂] at ev₂
            obtain ⟨fl₁,hfl₁,ev₁⟩ := ok_bind ev₁
            obtain ⟨fl₂,hfl₂,ev₂⟩ := ok_bind ev₂
            cases ev₁; cases ev₂
            obtain ⟨hraw_f,hraw_o,_⟩ := suppressionType_facts hsum hin hsup
            have hsup_mem : raw.membership.trust =
                (if !drop then prev.ty.membership else prev.ty.membership.join (prev.ty.all.join basePlan.ty.all)).trust := by
              unfold suppressionType at hsup
              simp only [hsum,hin,Option.map_some] at hsup
              obtain ⟨_,_,hsup⟩ := ok_bind hsup
              obtain ⟨_,_,hsup⟩ := ok_bind hsup
              have hdo : (do
                  let d := prev.ty.all.join basePlan.ty.all
                  let changes := prev.ty.fields.map (suppressedField drop cols aggs ((ctx.coarser.lookup i).getD []) tags d)
                  let eligible := changes.foldl (fun (l : Label) (pair : Field × Label) => l.join pair.2) bottom
                  let out := {prev.ty with fields := changes.map Prod.fst}
                  if !drop then return ← authorize tags eligible out
                  let out := {out with membership := prev.ty.membership.join d,order := prev.ty.order.join d}
                  if (← out.labels ns).tags.any tags.contains then return ← authorize tags eligible out
                  authorize tags (eligible.join out.membership) {out with membership := out.membership.clear tags}) = .ok raw := by
                cases cols with
                | none => obtain ⟨_,_,hsup⟩ := ok_bind hsup; exact hsup
                | some names =>
                  obtain ⟨_,_,hsup⟩ := ok_bind hsup
                  obtain ⟨_,_,hsup⟩ := ok_bind hsup
                  obtain ⟨_,_,hsup⟩ := ok_bind hsup; exact hsup
              cases drop with
              | false =>
                simp only [Bool.not_false,↓reduceIte,authorize] at hdo ⊢
                split at hdo
                · cases hdo; rfl
                · cases hdo
              | true =>
                simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hdo ⊢
                obtain ⟨_,_,hdo⟩ := ok_bind hdo
                split at hdo
                · unfold authorize at hdo
                  split at hdo
                  · cases hdo; rfl
                  · cases hdo
                · unfold authorize at hdo
                  split at hdo
                  · cases hdo; cases (prev.ty.membership.join (prev.ty.all.join basePlan.ty.all)); rfl
                  · cases hdo
            let d := prev.ty.all.join basePlan.ty.all
            cases hdt : d.trust with
            | trusted =>
              obtain ⟨ht_sum,ht_base⟩ := (trust_join_eq _ _).mp hdt
              have hseq := all_trusted_eq (typed_lookup ht₁ hpj hbs₁) (typed_lookup ht₂ hpj hbs₂) ht_sum
                (hprev j prev sum₁ sum₂ hj hpj hbs₁ hbs₂)
              have hbeq := all_trusted_eq (typed_lookup ht₁ hin hbb₁) (typed_lookup ht₂ hin hbb₂) ht_base
                (hprev base basePlan base₁ base₂ (by omega) hin hbb₁ hbb₂)
              subst hseq; subst hbeq
              rw [hfl₁] at hfl₂; injection hfl₂ with hfeq; subst hfeq
              exact projTable_refl trustLevel _ _
            | untrusted =>
              cases hdr : drop with
              | true =>
                intro hmq
                rw [hdr] at hsup_mem
                simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hsup_mem
                rw [trustLevel_keep_iff,hm,hsup_mem,trust_join_eq] at hmq
                have hdt' : (prev.ty.all.join basePlan.ty.all).trust = .untrusted := hdt
                rw [hdt'] at hmq; cases hmq.2
              | false =>
                have hno_sup : ∀ f ∈ prev.ty.fields,
                    (suppressedField false cols aggs ((ctx.coarser.lookup i).getD []) tags d f).1.label.trust = .trusted →
                    f.label.trust = .trusted ∧ maskable false cols aggs f.name = false := by
                  intro f _ htr
                  unfold suppressedField at htr
                  have hclr : ∀ (b : Bool) (l : Label), (if b then l.clear tags else l).trust = l.trust := fun b l => by
                    cases b <;> cases l <;> rfl
                  dsimp only at htr
                  rw [hclr] at htr
                  cases hmk : maskable false cols aggs f.name with
                  | false => simp only [hmk,Bool.false_eq_true,↓reduceIte] at htr; exact ⟨htr,rfl⟩
                  | true =>
                    simp only [hmk,↓reduceIte,trust_join_eq] at htr
                    rw [hdt] at htr; cases htr.2
                have hmask_proj : ∀ (rs : Rows) (fl : List (List Bool)), typedBag prev.ty rs →
                    (maskRows prev.ty false cols aggs fl rs).map (projRow trustLevel qty.fields) =
                    rs.map (projRow trustLevel qty.fields) := by
                  intro rs fl htr
                  have hrow_same : ∀ (row : List Value) (hidden : String → Bool),
                      row.length = prev.ty.fields.length →
                      projRow trustLevel qty.fields ((prev.ty.fields.zip row).map (maskedValue false cols aggs hidden)) =
                      projRow trustLevel qty.fields row := by
                    intro row hidden hrlen
                    rw [hfs,hraw_f,hdr]
                    have aux : ∀ (fs : List Field) (vs : List Value),
                        (∀ f ∈ fs, f ∈ prev.ty.fields) → vs.length = fs.length →
                        projRow trustLevel ((fs.map (suppressedField false cols aggs ((ctx.coarser.lookup i).getD []) tags d)).map Prod.fst)
                          ((fs.zip vs).map (maskedValue false cols aggs hidden)) =
                        projRow trustLevel ((fs.map (suppressedField false cols aggs ((ctx.coarser.lookup i).getD []) tags d)).map Prod.fst) vs := by
                      intro fs
                      induction fs with
                      | nil => intro vs _ _; cases vs <;> rfl
                      | cons f fs ihf =>
                        intro vs hsub hvl
                        cases vs with
                        | nil => simp at hvl
                        | cons v vs =>
                          simp only [List.length_cons,Nat.succ.injEq] at hvl
                          simp only [List.map_cons,List.zip_cons_cons,projRow,List.filterMap_cons]
                          cases hk : trustLevel.keep (suppressedField false cols aggs ((ctx.coarser.lookup i).getD []) tags d f).1.label with
                          | false =>
                            simp only [Bool.false_eq_true,↓reduceIte]
                            exact ihf vs (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) hvl
                          | true =>
                            have hnt := (hno_sup f (hsub f List.mem_cons_self) (by simpa [trustLevel] using hk)).2
                            have hmv : maskedValue false cols aggs hidden (f,v) = v := by simp [maskedValue,hnt]
                            simp only [hmv,↓reduceIte]
                            exact congrArg (v :: ·) (ihf vs (fun g hg => hsub g (List.mem_cons_of_mem _ hg)) hvl)
                    exact aux prev.ty.fields row (fun _ h => h) hrlen
                  unfold maskRows
                  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
                  have hfm : ∀ (xs : List (List Value × Nat)),
                      (∀ pair ∈ xs, pair.1.length = prev.ty.fields.length) →
                      (xs.filterMap fun p =>
                        let hidden : String → Bool := fun n =>
                          match cols with
                          | none => fl.any (fun ys => ys[p.2]?.getD false)
                          | some _ => (fl[(aggs.map Prod.fst).idxOf n + 1]?.bind (fun ys => ys[p.2]?)).getD false
                        some ((prev.ty.fields.zip p.1).map (maskedValue false cols aggs hidden))).map
                        (projRow trustLevel qty.fields) =
                      (xs.map Prod.fst).map (projRow trustLevel qty.fields) := by
                    intro xs hxs
                    induction xs with
                    | nil => rfl
                    | cons p ps ihp =>
                      simp only [List.filterMap_cons,List.map_cons]
                      rw [hrow_same p.1 _ (hxs p List.mem_cons_self),ihp fun q hq => hxs q (List.mem_cons_of_mem _ hq)]
                  have h1 := hfm rs.zipIdx fun p hp => by
                    have hm := List.mem_zipIdx_iff_getElem?.mp hp
                    have : p.1 ∈ rs := List.mem_of_getElem? hm
                    exact (htr.2 p.1 this).1
                  have hfst : rs.zipIdx.map Prod.fst = rs := by
                    have aux : ∀ (l : Rows) (n : Nat), (l.zipIdx n).map Prod.fst = l := by
                      intro l
                      induction l with
                      | nil => intro _; rfl
                      | cons x xs ih => intro n; simp [List.zipIdx_cons,ih (n + 1)]
                    exact aux rs 0
                  rw [hfst] at h1
                  exact h1
                have hpr_weaken : ∀ (r₁ r₂ : List Value),
                    r₁.length = prev.ty.fields.length → r₂.length = prev.ty.fields.length →
                    projRow trustLevel prev.ty.fields r₁ = projRow trustLevel prev.ty.fields r₂ →
                    projRow trustLevel qty.fields r₁ = projRow trustLevel qty.fields r₂ := by
                  intro r₁ r₂ h1 h2 hp
                  apply projRow_weaken trustLevel (fs₁ := prev.ty.fields) (fs₂ := qty.fields)
                    (by rw [hfs,hraw_f]; simp) h1 h2 ?_ hp
                  intro pair hmem hkt
                  rw [hfs,hraw_f,hdr,List.map_map] at hmem
                  let g : Field → Field := Prod.fst ∘ suppressedField false cols aggs ((ctx.coarser.lookup i).getD []) tags d
                  have hmem' : pair ∈ (prev.ty.fields.map id).zip (prev.ty.fields.map g) := by
                    simpa [List.map_id,g,d] using hmem
                  obtain ⟨f,hf,heq⟩ := zip_map_mem_iff prev.ty.fields id g pair hmem'
                  subst heq; dsimp only [id,g,Function.comp_def] at hkt ⊢
                  have := (hno_sup f hf (by simpa [trustLevel] using hkt)).1
                  simp [trustLevel,this]
                intro hmq
                have hmp : trustLevel.keep prev.ty.membership = true := by
                  rw [hdr] at hsup_mem
                  simp only [Bool.not_false,↓reduceIte] at hsup_mem
                  rw [trustLevel_keep_iff,hm,hsup_mem] at hmq
                  simp [trustLevel,hmq]
                have hop : trustLevel.keep qty.order = trustLevel.keep prev.ty.order := by
                  rw [ho,hraw_o,hdr]; rfl
                rw [hop]
                have hprev' := hprev j prev sum₁ sum₂ hj hpj hbs₁ hbs₂ hmp
                rw [hmask_proj sum₁ fl₁ (typed_lookup ht₁ hpj hbs₁),hmask_proj sum₂ fl₂ (typed_lookup ht₂ hpj hbs₂)]
                cases hord : trustLevel.keep prev.ty.order with
                | true =>
                  simp only [hord,↓reduceIte] at hprev' ⊢
                  have hlen : sum₁.length = sum₂.length := by have := congrArg List.length hprev'; simpa using this
                  apply List.ext_getElem (by simp [hlen])
                  intro idx hi1 hi2
                  simp only [List.getElem_map]
                  have i1 : idx < sum₁.length := by simpa using hi1
                  have i2 : idx < sum₂.length := by simpa using hi2
                  have hpr := congrArg (·[idx]?) hprev'; simp [i1,i2] at hpr
                  exact hpr_weaken _ _ ((typed_lookup ht₁ hpj hbs₁).2 _ (List.getElem_mem i1)).1
                    ((typed_lookup ht₂ hpj hbs₂).2 _ (List.getElem_mem i2)).1 hpr
                | false =>
                  simp only [hord,Bool.false_eq_true,↓reduceIte] at hprev' ⊢
                  exact map_perm_of_agree (projRow trustLevel prev.ty.fields) (projRow trustLevel prev.ty.fields)
                    (projRow trustLevel qty.fields) (projRow trustLevel qty.fields) hprev'
                    fun x hx y hy eq => hpr_weaken x y ((typed_lookup ht₁ hpj hbs₁).2 x hx).1
                      ((typed_lookup ht₂ hpj hbs₂).2 y hy).1 eq

end DanaCore
