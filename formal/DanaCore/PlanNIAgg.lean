import DanaCore.PlanNIRel

namespace DanaCore

theorem derive_ordered_eq (lv : Level) {t out : TableTy} {xs : List NamedExpr} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (prev : a.map (projRow lv t.fields) = b.map (projRow lv t.fields))
    (hfields : ∀ f ∈ out.fields,
      match xs.lookup f.name with
      | none => t.fields.find? (·.name == f.name) = some f
      | some e =>
        (identityAssignment f.name e = true → ∃ old, t.fields.find? (·.name == f.name) = some old ∧ old.label = f.label) ∧
        (identityAssignment f.name e = false → f.label = e.label))
    (hag : ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length) n e,
      xs.lookup n = some e → lv.keep e.label = true →
      ∀ v₁ v₂, evalExpr (t.names.zip (a[k]'hk₁)) e = .ok v₁ → evalExpr (t.names.zip (b[k]'hk₂)) e = .ok v₂ → v₁ = v₂)
    (ev₁ : a.mapM (fun r => do
        let original := t.names.zip r
        let updates ← xs.mapM fun pair : NamedExpr => do return (pair.1,← evalExpr original pair.2)
        return out.names.filterMap fun n => (updates ++ original).lookup n) = .ok r₁)
    (ev₂ : b.mapM (fun r => do
        let original := t.names.zip r
        let updates ← xs.mapM fun pair : NamedExpr => do return (pair.1,← evalExpr original pair.2)
        return out.names.filterMap fun n => (updates ++ original).lookup n) = .ok r₂) :
    r₁.map (projRow lv out.fields) = r₂.map (projRow lv out.fields) := by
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
  have aux : ∀ (as bs : Rows) {o₁ o₂ : Rows},
      (∀ r ∈ as, r.length = t.fields.length) → (∀ r ∈ bs, r.length = t.fields.length) →
      as.map (projRow lv t.fields) = bs.map (projRow lv t.fields) →
      (∀ k (hk₁ : k < as.length) (hk₂ : k < bs.length) n e,
        xs.lookup n = some e → lv.keep e.label = true →
        ∀ v₁ v₂, evalExpr (t.names.zip (as[k]'hk₁)) e = .ok v₁ → evalExpr (t.names.zip (bs[k]'hk₂)) e = .ok v₂ → v₁ = v₂) →
      as.mapM (fun r => (xs.mapM fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)).map
        (fun ups => out.names.filterMap fun n => (ups ++ t.names.zip r).lookup n)) = .ok o₁ →
      bs.mapM (fun r => (xs.mapM fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)).map
        (fun ups => out.names.filterMap fun n => (ups ++ t.names.zip r).lookup n)) = .ok o₂ →
      o₁.map (projRow lv out.fields) = o₂.map (projRow lv out.fields) := by
    intro as
    induction as with
    | nil => intro bs o₁ o₂ _ _ heq _ h₁ h₂; cases bs <;> simp at heq; cases h₁; cases h₂; rfl
    | cons x xs' ih =>
      intro bs o₁ o₂ hx hy heq hag' h₁ h₂
      cases bs with
      | nil => simp at heq
      | cons y ys' =>
        simp only [List.map_cons,List.cons.injEq] at heq
        rw [List.mapM_cons] at h₁ h₂
        obtain ⟨u₁,hu₁,h₁⟩ := ok_bind h₁
        obtain ⟨ts₁,hts₁,h₁⟩ := ok_bind h₁
        cases h₁
        obtain ⟨u₂,hu₂,h₂⟩ := ok_bind h₂
        obtain ⟨ts₂,hts₂,h₂⟩ := ok_bind h₂
        cases h₂
        simp only [List.map_cons,List.cons.injEq]
        refine ⟨deriveRow_proj_eq lv (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1 hfields
            (hag' 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) hu₁ hu₂,
          ih ys' (fun r hr => hx r (List.mem_cons_of_mem _ hr)) (fun r hr => hy r (List.mem_cons_of_mem _ hr))
            heq.2 (fun k hk₁ hk₂ => hag' (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)) hts₁ hts₂⟩
  exact aux a b (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) prev hag ev₁ ev₂

theorem derive_perm_eq (lv : Level) {t out : TableTy} {xs : List NamedExpr} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (prev : (a.map (projRow lv t.fields)).Perm (b.map (projRow lv t.fields)))
    (hfields : ∀ f ∈ out.fields,
      match xs.lookup f.name with
      | none => t.fields.find? (·.name == f.name) = some f
      | some e =>
        (identityAssignment f.name e = true → ∃ old, t.fields.find? (·.name == f.name) = some old ∧ old.label = f.label) ∧
        (identityAssignment f.name e = false → f.label = e.label))
    (hag : ∀ x ∈ a, ∀ y ∈ b, projRow lv t.fields x = projRow lv t.fields y →
      ∀ n e, xs.lookup n = some e → lv.keep e.label = true →
      ∀ v₁ v₂, evalExpr (t.names.zip x) e = .ok v₁ → evalExpr (t.names.zip y) e = .ok v₂ → v₁ = v₂)
    (ev₁ : a.mapM (fun r => do
        let original := t.names.zip r
        let updates ← xs.mapM fun pair : NamedExpr => do return (pair.1,← evalExpr original pair.2)
        return out.names.filterMap fun n => (updates ++ original).lookup n) = .ok r₁)
    (ev₂ : b.mapM (fun r => do
        let original := t.names.zip r
        let updates ← xs.mapM fun pair : NamedExpr => do return (pair.1,← evalExpr original pair.2)
        return out.names.filterMap fun n => (updates ++ original).lookup n) = .ok r₂) :
    (r₁.map (projRow lv out.fields)).Perm (r₂.map (projRow lv out.fields)) := by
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
  let stepRow := fun r => (xs.mapM fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)).map
    (fun ups => out.names.filterMap fun n => (ups ++ t.names.zip r).lookup n)
  have hmapM_eq : ∀ (rs out' : Rows), rs.mapM stepRow = .ok out' →
      (∀ r ∈ rs, ∃ u, stepRow r = .ok u) ∧
      out' = rs.map (fun r => match stepRow r with | .ok u => u | .error _ => []) := by
    intro rs
    induction rs with
    | nil => intro out' h; cases h; exact ⟨by simp,rfl⟩
    | cons r rs ih =>
      intro out' h; rw [List.mapM_cons] at h
      obtain ⟨u,hu,h⟩ := ok_bind h
      obtain ⟨us,hus,h⟩ := ok_bind h
      cases h
      obtain ⟨ih1,ih2⟩ := ih us hus
      refine ⟨fun x hx => ?_,by simp [hu,ih2]⟩
      rcases List.mem_cons.mp hx with rfl|ht
      · exact ⟨u,hu⟩
      · exact ih1 x ht
  obtain ⟨ha,rfl⟩ := hmapM_eq a r₁ ev₁
  obtain ⟨hb,rfl⟩ := hmapM_eq b r₂ ev₂
  simp only [List.map_map]
  apply map_perm_of_agree (projRow lv t.fields) (projRow lv t.fields) _ _ prev
  intro x hx y hy eq
  obtain ⟨u₁,hu₁⟩ := ha x hx
  obtain ⟨u₂,hu₂⟩ := hb y hy
  simp only [Function.comp_def,hu₁,hu₂]
  exact deriveRow_proj_eq lv (ht₁.2 x hx).1 (ht₂.2 y hy).1 eq hfields (hag x hx y hy eq) hu₁ hu₂

theorem mapM_length {α β : Type} {f : α → Except Code β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_, _, h⟩ := ok_bind h
    obtain ⟨_, htl, h⟩ := ok_bind h
    cases h; simp [ih htl]

theorem mapM_getElem {α β : Type} {f : α → Except Code β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {k : Nat} (hk : k < xs.length) :
    f (xs[k]'hk) = .ok (ys[k]'(by rw [mapM_length h]; exact hk)) := by
  induction xs generalizing ys k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,hv,h⟩ := ok_bind h
    obtain ⟨vs,hvs,h⟩ := ok_bind h
    cases h
    cases k with
    | zero => exact hv
    | succ k => exact ih hvs (Nat.lt_of_succ_lt_succ hk)

theorem projTable_summarize (lv : Level) {t out : TableTy} {reads : List Nat} {j : Nat} {ns : List String}
    {aggs : List NamedAgg} {kl : Label} {keys : List Field} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hkl : t.labels ns = .ok kl) (hkeys : ns.mapM t.lookup = .ok keys)
    (hm : out.membership = if ns.isEmpty then bottom else t.axes.join kl)
    (ho : out.order = if ns.isEmpty then bottom else t.axes.join kl)
    (hl : out.fields.length = (keys.map (fun f : Field => {f with label := f.label.join (t.axes.join kl)}) ++
      aggs.map (summaryField t reads j (t.axes.join kl))).length)
    (hlab : ∀ pair ∈ out.fields.zip (keys.map (fun f : Field => {f with label := f.label.join (t.axes.join kl)}) ++
      aggs.map (summaryField t reads j (t.axes.join kl))), lv.keep pair.1.label = lv.keep pair.2.label)
    (prev : projTable lv t a b)
    (hag : lv.keep (t.axes.join kl) = true →
      ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length) x, x ∈ aggs →
      ∀ e, x.2.arg = some e → lv.keep e.label = true →
      ∀ v₁ v₂, evalExpr (t.names.zip (a[k]'hk₁)) e = .ok v₁ →
        evalExpr (t.names.zip (b[k]'hk₂)) e = .ok v₂ → v₁ = v₂)
    (ev₁ : summarize t ns aggs a = .ok r₁) (ev₂ : summarize t ns aggs b = .ok r₂) :
    projTable lv out r₁ r₂ := by
  unfold projTable at prev ⊢
  rw [hm,ho]
  intro hmem
  simp only [hmem,↓reduceIte]
  unfold summarize at ev₁ ev₂
  obtain ⟨args₁,ha₁,ev₁⟩ := ok_bind ev₁
  obtain ⟨args₂,ha₂,ev₂⟩ := ok_bind ev₂
  cases hd : lv.keep (t.axes.join kl) with
  | false =>
    cases hne : ns.isEmpty with
    | false => rw [hne] at hmem; simp [hd] at hmem
    | true =>
      have hns : ns = [] := List.isEmpty_iff.mp hne
      subst hns
      cases hkeys
      have hpart₁ : partitions t.names [] a = [([],a)] := by simp [partitions,groupKeys,project]
      have hpart₂ : partitions t.names [] b = [([],b)] := by simp [partitions,groupKeys,project]
      rw [hpart₁] at ev₁; rw [hpart₂] at ev₂
      rw [List.mapM_cons] at ev₁ ev₂
      obtain ⟨row₁,_,ev₁⟩ := ok_bind ev₁
      obtain ⟨rest₁,hrest₁,ev₁⟩ := ok_bind ev₁
      cases hrest₁; cases ev₁
      obtain ⟨row₂,_,ev₂⟩ := ok_bind ev₂
      obtain ⟨rest₂,hrest₂,ev₂⟩ := ok_bind ev₂
      cases hrest₂; cases ev₂
      have hnone : ∀ f ∈ ([] : List Field).map (fun f : Field => {f with label := f.label.join (t.axes.join kl)}) ++
          aggs.map (summaryField t reads j (t.axes.join kl)), lv.keep f.label = false := by
        intro f hf
        simp only [List.map_nil,List.nil_append,List.mem_map] at hf
        obtain ⟨x,_,rfl⟩ := hf
        simp only [summaryField,measureLabel]
        cases x.2.arg with
        | none => exact hd
        | some e => rw [lv.keep_join,hd]; rfl
      simp only [List.map_cons,List.cons.injEq,and_true]
      rw [projRow_congr_labels lv hl hlab,projRow_congr_labels lv hl hlab]
      simp only [List.reverse_nil]
      rw [projRow_empty_all lv hnone,projRow_empty_all lv hnone]
  | true =>
    have hd' := hd
    simp only [TableTy.axes,lv.keep_join_iff] at hd'
    have prev := prev hd'.1.1; simp only [hd'.1.2,↓reduceIte] at prev
    have hlenab : a.length = b.length := by have := congrArg List.length prev; simpa using this
    have hproj_k : ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length),
        projRow lv t.fields (a[k]'hk₁) = projRow lv t.fields (b[k]'hk₂) := by
      intro k hk₁ hk₂
      have := congrArg (·[k]?) prev
      simp [hk₁,hk₂] at this; exact this
    have hkey_k : ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length),
        project t.names ns (a[k]'hk₁) = project t.names ns (b[k]'hk₂) := fun k hk₁ hk₂ =>
      projRow_project lv hkl hd'.2 (ht₁.2 _ (List.getElem_mem hk₁)).1 (ht₂.2 _ (List.getElem_mem hk₂)).1 (hproj_k k hk₁ hk₂)
    have hgk : groupKeys t.names ns a = groupKeys t.names ns b := by
      unfold groupKeys
      split
      · rfl
      · congr 1
        apply List.ext_getElem (by simp [hlenab])
        intro k h₁ h₂
        simp only [List.getElem_map]
        exact hkey_k k (by simpa using h₁) (by simpa using h₂)
    have hpart_len : (partitions t.names ns a).length = (partitions t.names ns b).length := by
      simp [partitions,hgk]
    have hpart_fst : (partitions t.names ns a).map Prod.fst = (partitions t.names ns b).map Prod.fst := by
      simp [partitions,hgk]
    have hlen_r₁ := mapM_length ev₁
    have hlen_r₂ := mapM_length ev₂
    apply List.ext_getElem (by simp [hlen_r₁,hlen_r₂,hpart_len])
    intro g hg₁ hg₂
    simp only [List.getElem_map]
    have hga : g < (partitions t.names ns a).length := by simpa [hlen_r₁] using hg₁
    have hgb : g < (partitions t.names ns b).length := by simpa [hlen_r₂] using hg₂
    have hrow₁ := mapM_getElem ev₁ hga
    have hrow₂ := mapM_getElem ev₂ hgb
    have hkeq : (partitions t.names ns a)[g].1 = (partitions t.names ns b)[g].1 := by
      have := congrArg (·[g]?) hpart_fst
      simp [hga,hgb] at this; exact this
    obtain ⟨vals₁,hv₁,hrow₁⟩ := ok_bind hrow₁
    have heq₁ : r₁[g]'(by simpa using hg₁) = (partitions t.names ns a)[g].1 ++ vals₁ := (Except.ok.inj hrow₁).symm
    obtain ⟨vals₂,hv₂,hrow₂⟩ := ok_bind hrow₂
    have heq₂ : r₂[g]'(by simpa using hg₂) = (partitions t.names ns b)[g].1 ++ vals₂ := (Except.ok.inj hrow₂).symm
    rw [heq₁,heq₂]
    have hklen : ((partitions t.names ns a)[g].1).length = (keys.map (fun f => {f with label := f.label.join (t.axes.join kl)})).length := by
      rw [List.length_map,mapM_length hkeys]
      have hgk_mem : (partitions t.names ns a)[g].1 ∈ groupKeys t.names ns a := by
        simp [partitions]
      unfold groupKeys at hgk_mem
      cases hne : ns.isEmpty with
      | true =>
        simp [hne] at hgk_mem; rw [hgk_mem,List.isEmpty_iff.mp hne]; rfl
      | false =>
        simp [hne] at hgk_mem
        have sub : ∀ xs : List (List Value), ∀ k ∈ firstPer id xs, k ∈ xs := by
          intro xs
          induction xs using ((measure (fun l : List (List Value) => l.length)).wf.induction) with
          | h xs ih =>
            cases xs with
            | nil => intro k hk; simp [firstPer] at hk
            | cons x rest =>
              intro k hk; rw [firstPer.eq_def] at hk
              rcases List.mem_cons.mp hk with rfl|ht
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_filter.mp (ih _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) k ht)).1
        obtain ⟨ra,hra,heqk⟩ := List.mem_map.mp (sub _ _ hgk_mem)
        rw [← heqk]
        have aux : ∀ ms : List String, (∀ m ∈ ms, m ∈ ns) → (project t.names ms ra).length = ms.length := by
          intro ms hms
          induction ms with
          | nil => simp [project]
          | cons m ms ih =>
            obtain ⟨fm,hfm⟩ := labels_member_found hkl m (hms m List.mem_cons_self)
            have hnm : fm.name = m := by have := List.find?_some hfm; simpa using this
            have hex : m ∈ t.names := List.mem_map.mpr ⟨fm,List.mem_of_find?_eq_some hfm,hnm⟩
            obtain ⟨w,hw⟩ := lookup_some_of_mem (ht₁.2 ra hra).1 hex
            simp only [project,TableTy.names,List.filterMap_cons,hw,List.length_cons,Nat.succ.injEq]
            exact ih fun x hx => hms x (List.mem_cons_of_mem _ hx)
        exact aux ns fun _ h => h
    rw [projRow_congr_labels lv hl hlab,projRow_congr_labels lv hl hlab]
    rw [projRow_append lv hklen,projRow_append lv (hkeq ▸ hklen),hkeq]
    congr 1
    have hvl1 : vals₁.length = aggs.length := by simpa using mapM_length hv₁
    have hvl2 : vals₂.length = aggs.length := by simpa using mapM_length hv₂
    have hagg_eq : ∀ idx (hidx : idx < aggs.length),
        lv.keep (summaryField t reads j (t.axes.join kl) (aggs[idx]'hidx)).label = true →
        vals₁[idx]'(by omega) = vals₂[idx]'(by omega) := by
      intro idx hidx hkagg
      have hcol : column (((a.zip args₁).filter fun (r,_) => project t.names ns r == (partitions t.names ns b)[g].1).map Prod.snd) idx =
          column (((b.zip args₂).filter fun (r,_) => project t.names ns r == (partitions t.names ns b)[g].1).map Prod.snd) idx := by
        have harg_k : ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length),
            (args₁[k]'(by rw [mapM_length ha₁]; exact hk₁))[idx]? =
            (args₂[k]'(by rw [mapM_length ha₂]; exact hk₂))[idx]? := by
          intro k hk₁ hk₂
          have ha1k := mapM_getElem ha₁ hk₁
          have ha2k := mapM_getElem ha₂ hk₂
          have h1i := mapM_getElem ha1k hidx
          have h2i := mapM_getElem ha2k hidx
          rw [List.getElem?_eq_getElem (by rw [mapM_length ha1k]; exact hidx),
            List.getElem?_eq_getElem (by rw [mapM_length ha2k]; exact hidx)]
          congr 1
          unfold argument at h1i h2i
          dsimp only at h1i h2i
          cases harg : (aggs[idx]'hidx).2.arg with
          | none =>
            rw [harg] at h1i h2i
            rw [← Except.ok.inj h1i,← Except.ok.inj h2i]
          | some e =>
            rw [harg] at h1i h2i
            obtain ⟨v₁,ev₁,h1i⟩ := ok_bind h1i
            obtain ⟨v₂,ev₂,h2i⟩ := ok_bind h2i
            have hke : lv.keep e.label = true := by
              simp only [summaryField,measureLabel,harg,lv.keep_join_iff] at hkagg; exact hkagg.2
            rw [← Except.ok.inj h1i,← Except.ok.inj h2i]
            exact congrArg Value.payload (hag hd k hk₁ hk₂ _ (List.getElem_mem hidx) e harg hke v₁ v₂ ev₁ ev₂)
        have hstep : ∀ (n : Nat) (hn₁ : n ≤ a.length) (hn₂ : n ≤ b.length),
            column ((((a.take n).zip (args₁.take n)).filter fun (r,_) => project t.names ns r == (partitions t.names ns b)[g].1).map Prod.snd) idx =
            column ((((b.take n).zip (args₂.take n)).filter fun (r,_) => project t.names ns r == (partitions t.names ns b)[g].1).map Prod.snd) idx := by
          intro n
          induction n with
          | zero => intro _ _; simp [column]
          | succ n ih =>
            intro hn₁ hn₂
            have ha1l := mapM_length ha₁
            have ha2l := mapM_length ha₂
            rw [List.take_succ_eq_append_getElem (by omega),List.take_succ_eq_append_getElem (by omega),
              List.take_succ_eq_append_getElem (by omega),List.take_succ_eq_append_getElem (by omega)]
            rw [List.zip_append (by simp; omega),List.zip_append (by simp; omega)]
            simp only [List.filter_append,List.map_append,column,List.filterMap_append,List.zip_cons_cons,
              List.zip_nil_right,List.filter_cons,List.filter_nil,hkey_k n (by omega) (by omega)]
            have ihr := ih (by omega) (by omega)
            unfold column at ihr
            rw [ihr]
            cases (project t.names ns (b[n]'(by omega)) == (partitions t.names ns b)[g].1) with
            | false => simp
            | true =>
              simp only [↓reduceIte,List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil]
              rw [harg_k n (by omega) (by omega)]
        have hfin := hstep a.length (Nat.le_refl _) (by omega)
        have ha1l := mapM_length ha₁
        have ha2l := mapM_length ha₂
        rw [List.take_of_length_le (Nat.le_refl _),List.take_of_length_le (by omega),
          List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at hfin
        exact hfin
      have hv1i := mapM_getElem (f := summaryValue _) hv₁ (k := idx) (by simp [hidx])
      have hv2i := mapM_getElem (f := summaryValue _) hv₂ (k := idx) (by simp [hidx])
      simp only [List.getElem_zipIdx,Nat.zero_add,List.get_eq_getElem] at hv1i hv2i
      unfold summaryValue at hv1i hv2i
      dsimp only at hv1i hv2i
      rw [hkeq] at hv1i
      rw [hcol] at hv1i
      rw [hv1i] at hv2i; exact Except.ok.inj hv2i
    have hproj_aggs : ∀ (k : Nat) (hk : k ≤ aggs.length),
        projRow lv ((aggs.take k).map (summaryField t reads j (t.axes.join kl))) (vals₁.take k) =
        projRow lv ((aggs.take k).map (summaryField t reads j (t.axes.join kl))) (vals₂.take k) := by
      intro k
      induction k with
      | zero => intro _; simp [projRow]
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by omega),List.map_append,
          List.take_succ_eq_append_getElem (by omega : k < vals₁.length),
          List.take_succ_eq_append_getElem (by omega : k < vals₂.length)]
        rw [projRow_append lv (by simp; omega),projRow_append lv (by simp; omega)]
        rw [ih (by omega)]
        congr 1
        simp only [List.map_cons,List.map_nil,projRow,List.zip_cons_cons,List.zip_nil_right,List.filterMap_cons,
          List.filterMap_nil]
        cases hka : lv.keep (summaryField t reads j (t.axes.join kl) (aggs[k]'(by omega))).label with
        | false => simp
        | true => simp [hagg_eq k (by omega) hka]
    have hfin := hproj_aggs aggs.length (Nat.le_refl _)
    simpa [List.take_of_length_le (Nat.le_refl _),List.take_of_length_le (show vals₁.length ≤ aggs.length by omega),
      List.take_of_length_le (show vals₂.length ≤ aggs.length by omega)] using hfin

theorem windowValue_congr {a₁ a₂ : List (List Payload)} {k₁ k₂ r₁ r₂ : Nat} {e : NamedWin × Nat}
    (hk : k₁ = k₂) (hr : r₁ = r₂) (hc : column a₁ e.2 = column a₂ e.2) :
    windowValue a₁ k₁ r₁ e = windowValue a₂ k₂ r₂ e := by
  rcases e with ⟨⟨_,w⟩,j⟩; subst hk; subst hr; unfold windowValue; dsimp only at hc ⊢; rw [hc]

theorem projTable_window (lv : Level) {t out : TableTy} {reads : List Nat} {i : Nat} {ns : List String}
    {os : List Order} {wins : List NamedWin} {kl ol : Label} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hkl : t.labels ns = .ok kl) (hol : t.labels (os.map Order.name) = .ok ol)
    (hm : out.membership = t.membership) (ho : out.order = t.order)
    (hf : out.fields = t.fields ++ wins.map (windowField t reads i ((t.axes.join kl).join ol)))
    (prev : projTable lv t a b)
    (hag : lv.keep ((t.axes.join kl).join ol) = true →
      ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length) x, x ∈ wins →
      ∀ e, x.2.arg = some e → lv.keep e.label = true →
      ∀ v₁ v₂, evalExpr (t.names.zip (a[k]'hk₁)) e = .ok v₁ →
        evalExpr (t.names.zip (b[k]'hk₂)) e = .ok v₂ → v₁ = v₂)
    (ev₁ : windowRows t ns os wins a = .ok r₁) (ev₂ : windowRows t ns os wins b = .ok r₂) :
    projTable lv out r₁ r₂ := by
  unfold windowRows at ev₁ ev₂
  obtain ⟨args₁,ha₁,ev₁⟩ := ok_bind ev₁
  obtain ⟨args₂,ha₂,ev₂⟩ := ok_bind ev₂
  let d := (t.axes.join kl).join ol
  unfold projTable at prev ⊢
  rw [hm,ho,hf]
  intro hmem
  have prev := prev hmem
  cases hd : lv.keep d with
  | false =>
    have hnone : ∀ f ∈ wins.map (windowField t reads i d), lv.keep f.label = false := by
      intro f hf'
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf'
      simp only [windowField,measureLabel]
      cases x.2.arg <;> simp [lv.keep_join,hd]
    have hstrip : ∀ (rs : Rows) (args : List (List Payload)) (out' : Rows),
        typedBag t rs →
        rs.zipIdx.mapM (fun p : List Value × Nat => do
          let sorted : List (List Value × Nat) := windowOrder t ns os rs p.1
          let k := sorted.findIdx (fun x : List Value × Nat => x.2 == p.2)
          let rank := sorted.findIdx (fun x : List Value × Nat => rowOrder t.names x.1 p.1 os == Ordering.eq)
          let ordered := sorted.filterMap (fun x : List Value × Nat => args[x.2]?)
          return p.1 ++ (← wins.zipIdx.mapM (windowValue ordered k rank))) = .ok out' →
        out'.map (projRow lv (t.fields ++ wins.map (windowField t reads i d))) = rs.map (projRow lv t.fields) := by
      intro rs args out' htr hev
      have hlen := mapM_length hev
      apply List.ext_getElem (by simp [hlen])
      intro idx h1 h2
      simp only [List.getElem_map]
      have hidx : idx < rs.zipIdx.length := by simpa [hlen] using h1
      have hstep := mapM_getElem hev hidx
      simp only [List.getElem_zipIdx,Nat.zero_add] at hstep
      obtain ⟨ws,_,hstep⟩ := ok_bind hstep
      have heqo : out'[idx]'(by simpa using h1) = rs[idx]'(by simpa using h2) ++ ws := (Except.ok.inj hstep).symm
      rw [heqo,projRow_append lv (htr.2 _ (List.getElem_mem (by simpa using h2))).1,projRow_empty_all lv hnone,List.append_nil]
    have hstrip₁ := hstrip a args₁ r₁ ht₁ ev₁
    have hstrip₂ := hstrip b args₂ r₂ ht₂ ev₂
    rw [hstrip₁,hstrip₂]
    exact prev
  | true =>
    have hd' := hd
    simp only [d,TableTy.axes,lv.keep_join_iff] at hd'
    obtain ⟨⟨⟨_,hoa⟩,hkk⟩,hko⟩ := hd'
    simp only [hoa,↓reduceIte] at prev
    simp only [hoa,↓reduceIte]
    have hlenab : a.length = b.length := by have := congrArg List.length prev; simpa using this
    have hproj_k : ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length),
        projRow lv t.fields (a[k]'hk₁) = projRow lv t.fields (b[k]'hk₂) := by
      intro k hk₁ hk₂
      have := congrArg (·[k]?) prev
      simp [hk₁,hk₂] at this; exact this
    have hzip_eq : a.zipIdx.map (fun p => (projRow lv t.fields p.1,p.2)) =
        b.zipIdx.map (fun p => (projRow lv t.fields p.1,p.2)) := by
      apply List.ext_getElem (by simp [hlenab])
      intro k h1 h2
      simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
      exact congrArg (·, k) (hproj_k k (by simpa using h1) (by simpa using h2))
    have hlen₁ := mapM_length ev₁
    have hlen₂ := mapM_length ev₂
    apply List.ext_getElem (by simp [hlen₁,hlen₂,hlenab])
    intro rowIdx h1 h2
    simp only [List.getElem_map]
    have hr1 : rowIdx < a.length := by simpa [hlen₁] using h1
    have hr2 : rowIdx < b.length := by simpa [hlen₂] using h2
    have hstep₁ := mapM_getElem ev₁ (by simpa using hr1)
    have hstep₂ := mapM_getElem ev₂ (by simpa using hr2)
    simp only [List.getElem_zipIdx,Nat.zero_add] at hstep₁ hstep₂
    obtain ⟨ws₁,hws₁,hstep₁⟩ := ok_bind hstep₁
    have heqr₁ : r₁[rowIdx]'(by simpa using h1) = (a[rowIdx]'hr1) ++ ws₁ := (Except.ok.inj hstep₁).symm
    obtain ⟨ws₂,hws₂,hstep₂⟩ := ok_bind hstep₂
    have heqr₂ : r₂[rowIdx]'(by simpa using h2) = (b[rowIdx]'hr2) ++ ws₂ := (Except.ok.inj hstep₂).symm
    rw [heqr₁,heqr₂]
    rw [projRow_append lv (ht₁.2 _ (List.getElem_mem hr1)).1,projRow_append lv (ht₂.2 _ (List.getElem_mem hr2)).1]
    rw [hproj_k rowIdx hr1 hr2]
    congr 1
    have hwo_eq : (windowOrder t ns os a (a[rowIdx]'hr1)).map (fun p => (projRow lv t.fields p.1,p.2)) =
        (windowOrder t ns os b (b[rowIdx]'hr2)).map (fun p => (projRow lv t.fields p.1,p.2)) := by
      unfold windowOrder
      have hflt : (a.zipIdx.filter fun p => project t.names ns p.1 == project t.names ns (a[rowIdx]'hr1)).map
            (fun p => (projRow lv t.fields p.1,p.2)) =
          (b.zipIdx.filter fun p => project t.names ns p.1 == project t.names ns (b[rowIdx]'hr2)).map
            (fun p => (projRow lv t.fields p.1,p.2)) := by
        apply filter_map_eq _ _ _ hzip_eq
        intro x hx y hy eq
        have hx' : x.1 ∈ a := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx)
        have hy' : y.1 ∈ b := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hy)
        have ex : projRow lv t.fields x.1 = projRow lv t.fields y.1 := (Prod.mk.inj eq).1
        rw [projRow_project lv hkl hkk (ht₁.2 _ hx').1 (ht₂.2 _ hy').1 ex,
          projRow_project lv hkl hkk (ht₁.2 _ (List.getElem_mem hr1)).1 (ht₂.2 _ (List.getElem_mem hr2)).1 (hproj_k rowIdx hr1 hr2)]
      apply mergeSort_map_eq _ _ _ _ _ hflt
      intro u hu v hv u' hu' v' hv' eu ev
      have hu1 : u.1 ∈ a := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hu).1)
      have hv1 : v.1 ∈ a := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hv).1)
      have hu2 : u'.1 ∈ b := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hu').1)
      have hv2 : v'.1 ∈ b := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hv').1)
      rw [projRow_rowOrder lv hol hko (ht₁.2 _ hu1).1 (ht₂.2 _ hu2).1 (ht₁.2 _ hv1).1 (ht₂.2 _ hv2).1
        (Prod.mk.inj eu).1 (Prod.mk.inj ev).1]
    have hidx_eq : (windowOrder t ns os a (a[rowIdx]'hr1)).map Prod.snd =
        (windowOrder t ns os b (b[rowIdx]'hr2)).map Prod.snd := by
      have := congrArg (List.map Prod.snd) hwo_eq
      simpa [List.map_map,Function.comp_def] using this
    have hk_eq : (windowOrder t ns os a (a[rowIdx]'hr1)).findIdx (·.2 == rowIdx) =
        (windowOrder t ns os b (b[rowIdx]'hr2)).findIdx (·.2 == rowIdx) := by
      have aux : ∀ (xs ys : List (List Value × Nat)), xs.map Prod.snd = ys.map Prod.snd →
          xs.findIdx (·.2 == rowIdx) = ys.findIdx (·.2 == rowIdx) := by
        intro xs
        induction xs with
        | nil => intro ys h; cases ys <;> simp at h ⊢
        | cons x xs ih =>
          intro ys h; cases ys with
          | nil => simp at h
          | cons y ys =>
            simp only [List.map_cons,List.cons.injEq] at h
            simp only [List.findIdx_cons,h.1]
            cases (y.2 == rowIdx) <;> simp [ih ys h.2]
      exact aux _ _ hidx_eq
    have hrank_eq : (windowOrder t ns os a (a[rowIdx]'hr1)).findIdx (fun x => rowOrder t.names x.1 (a[rowIdx]'hr1) os == .eq) =
        (windowOrder t ns os b (b[rowIdx]'hr2)).findIdx (fun x => rowOrder t.names x.1 (b[rowIdx]'hr2) os == .eq) := by
      have hmem₁ : ∀ p ∈ windowOrder t ns os a (a[rowIdx]'hr1), p.1 ∈ a := fun p hp =>
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp ((List.mergeSort_perm _ _).subset hp)).1)
      have hmem₂ : ∀ p ∈ windowOrder t ns os b (b[rowIdx]'hr2), p.1 ∈ b := fun p hp =>
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp ((List.mergeSort_perm _ _).subset hp)).1)
      have aux : ∀ (xs ys : List (List Value × Nat)),
          (∀ p ∈ xs, p.1 ∈ a) → (∀ p ∈ ys, p.1 ∈ b) →
          xs.map (fun p => (projRow lv t.fields p.1,p.2)) = ys.map (fun p => (projRow lv t.fields p.1,p.2)) →
          xs.findIdx (fun x => rowOrder t.names x.1 (a[rowIdx]'hr1) os == .eq) =
          ys.findIdx (fun x => rowOrder t.names x.1 (b[rowIdx]'hr2) os == .eq) := by
        intro xs
        induction xs with
        | nil => intro ys _ _ h; cases ys <;> simp at h ⊢
        | cons x xs ih =>
          intro ys hx hy h; cases ys with
          | nil => simp at h
          | cons y ys =>
            simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at h
            have hro := projRow_rowOrder lv hol hko (ht₁.2 _ (hx x List.mem_cons_self)).1 (ht₂.2 _ (hy y List.mem_cons_self)).1
              (ht₁.2 _ (List.getElem_mem hr1)).1 (ht₂.2 _ (List.getElem_mem hr2)).1 h.1.1 (hproj_k rowIdx hr1 hr2)
            simp only [List.findIdx_cons,hro]
            cases (rowOrder t.names y.1 (b[rowIdx]'hr2) os == .eq) <;>
              simp [ih ys (fun p hp => hx p (List.mem_cons_of_mem _ hp)) (fun p hp => hy p (List.mem_cons_of_mem _ hp)) h.2]
      exact aux _ _ hmem₁ hmem₂ hwo_eq
    have hwl1 : ws₁.length = wins.length := by simpa using mapM_length hws₁
    have hwl2 : ws₂.length = wins.length := by simpa using mapM_length hws₂
    have hwin_eq : ∀ widx (hw : widx < wins.length),
        lv.keep (windowField t reads i d (wins[widx]'hw)).label = true →
        ws₁[widx]'(by omega) = ws₂[widx]'(by omega) := by
      intro widx hw hkw
      have hcol : column ((windowOrder t ns os a (a[rowIdx]'hr1)).filterMap fun x => args₁[x.2]?) widx =
          column ((windowOrder t ns os b (b[rowIdx]'hr2)).filterMap fun x => args₂[x.2]?) widx := by
        have harg_k : ∀ m (hm : m < a.length),
            (args₁[m]'(by rw [mapM_length ha₁]; exact hm))[widx]? =
            (args₂[m]'(by rw [mapM_length ha₂]; omega))[widx]? := by
          intro m hm
          have ha1m := mapM_getElem ha₁ hm
          have ha2m := mapM_getElem ha₂ (by omega : m < b.length)
          have h1i := mapM_getElem ha1m hw
          have h2i := mapM_getElem ha2m hw
          rw [List.getElem?_eq_getElem (by rw [mapM_length ha1m]; exact hw),
            List.getElem?_eq_getElem (by rw [mapM_length ha2m]; exact hw)]
          congr 1
          unfold argument at h1i h2i
          dsimp only at h1i h2i
          cases harg : (wins[widx]'hw).2.arg with
          | none =>
            rw [harg] at h1i h2i
            rw [← Except.ok.inj h1i,← Except.ok.inj h2i]
          | some e =>
            rw [harg] at h1i h2i
            obtain ⟨v₁,ev₁,h1i⟩ := ok_bind h1i
            obtain ⟨v₂,ev₂,h2i⟩ := ok_bind h2i
            have hke : lv.keep e.label = true := by
              simp only [windowField,measureLabel,harg,lv.keep_join_iff] at hkw; exact hkw.2
            rw [← Except.ok.inj h1i,← Except.ok.inj h2i]
            exact congrArg Value.payload (hag hd m hm (by omega) _ (List.getElem_mem hw) e harg hke v₁ v₂ ev₁ ev₂)
        have hidx_lt : ∀ p ∈ windowOrder t ns os a (a[rowIdx]'hr1), p.2 < a.length := fun p hp => by
          have := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp ((List.mergeSort_perm _ _).subset hp)).1
          exact (List.getElem?_eq_some_iff.mp this).1
        have aux : ∀ (xs ys : List (List Value × Nat)),
            (∀ p ∈ xs, p.2 < a.length) → xs.map Prod.snd = ys.map Prod.snd →
            column (xs.filterMap fun x => args₁[x.2]?) widx = column (ys.filterMap fun x => args₂[x.2]?) widx := by
          intro xs
          induction xs with
          | nil => intro ys _ h; cases ys <;> simp [column] at h ⊢
          | cons x xs ih =>
            intro ys hx h; cases ys with
            | nil => simp at h
            | cons y ys =>
              simp only [List.map_cons,List.cons.injEq] at h
              have hlt := hx x List.mem_cons_self
              have hlt1 : x.2 < args₁.length := by rw [mapM_length ha₁]; exact hlt
              have hlt2 : y.2 < args₂.length := by rw [← h.1,mapM_length ha₂]; omega
              simp only [column,List.filterMap_cons,List.getElem?_eq_getElem hlt1,List.getElem?_eq_getElem hlt2]
              have ihr := ih ys (fun p hp => hx p (List.mem_cons_of_mem _ hp)) h.2
              unfold column at ihr
              have helem := harg_k x.2 hlt
              have hxy : x.2 = y.2 := h.1
              have helem' : (args₁[x.2]'hlt1)[widx]? = (args₂[y.2]'hlt2)[widx]? := by
                simpa [hxy] using helem
              rw [helem',ihr]
        exact aux _ _ hidx_lt hidx_eq
      have hv1i := mapM_getElem (f := windowValue _ _ _) hws₁ (k := widx) (by simp [hw])
      have hv2i := mapM_getElem (f := windowValue _ _ _) hws₂ (k := widx) (by simp [hw])
      simp only [List.getElem_zipIdx,Nat.zero_add] at hv1i hv2i
      have hweq := windowValue_congr (e := (wins[widx]'hw,widx)) hk_eq hrank_eq hcol
      rw [hweq] at hv1i
      rw [hv1i] at hv2i; exact Except.ok.inj hv2i
    have hproj_wins : ∀ (k : Nat) (hk : k ≤ wins.length),
        projRow lv ((wins.take k).map (windowField t reads i d)) (ws₁.take k) =
        projRow lv ((wins.take k).map (windowField t reads i d)) (ws₂.take k) := by
      intro k
      induction k with
      | zero => intro _; simp [projRow]
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by omega),List.map_append,
          List.take_succ_eq_append_getElem (by omega : k < ws₁.length),
          List.take_succ_eq_append_getElem (by omega : k < ws₂.length)]
        rw [projRow_append lv (by simp; omega),projRow_append lv (by simp; omega)]
        rw [ih (by omega)]
        congr 1
        simp only [List.map_cons,List.map_nil,projRow,List.zip_cons_cons,List.zip_nil_right,List.filterMap_cons,
          List.filterMap_nil]
        cases hkw : lv.keep (windowField t reads i d (wins[k]'(by omega))).label with
        | false => simp
        | true => simp [hwin_eq k (by omega) hkw]
    have hfin := hproj_wins wins.length (Nat.le_refl _)
    simpa [List.take_of_length_le (Nat.le_refl _),List.take_of_length_le (show ws₁.length ≤ wins.length by omega),
      List.take_of_length_le (show ws₂.length ≤ wins.length by omega)] using hfin

end DanaCore
