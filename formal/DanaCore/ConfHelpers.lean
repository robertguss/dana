import DanaCore.ConfPlan

namespace DanaCore

theorem retain_fields_len (t : TableTy) (keep : List String) :
    (retain t keep).fields.length = t.fields.length := by
  simp [retain]

theorem retain_fields_label_eq (lv : Level) (t : TableTy) (keep : List String) :
    ∀ pair ∈ (retain t keep).fields.zip t.fields, lv.keep pair.1.label = lv.keep pair.2.label := by
  unfold retain
  dsimp only
  have aux : ∀ (fs : List Field) (g : Field → Field), (∀ f, (g f).label = f.label) →
      ∀ pair ∈ (fs.map g).zip fs, lv.keep pair.1.label = lv.keep pair.2.label := by
    intro fs g hg
    induction fs with
    | nil => intro _ hc; cases hc
    | cons f fs ih =>
      intro pair hp
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at hp
      rcases hp with rfl|htl
      · simp [hg f]
      · exact ih pair htl
  exact aux t.fields _ (fun _ => rfl)

theorem projRow_retain (lv : Level) (t : TableTy) (keep : List String) (r : List Value) :
    projRow lv (retain t keep).fields r = projRow lv t.fields r :=
  projRow_congr_labels lv (retain_fields_len t keep) (retain_fields_label_eq lv t keep)

theorem projTable_retain_iff (lv : Level) (t : TableTy) (keep : List String) (a b : Rows) :
    projTable lv (retain t keep) a b ↔ projTable lv t a b := by
  have heq : projRow lv (retain t keep).fields = projRow lv t.fields := funext (projRow_retain lv t keep)
  unfold projTable
  rw [heq]
  simp only [retain]
  exact Iff.rfl

theorem priorTy_some {p : Program} {i j : Nat} {t : TableTy}
    (h : priorTy p i j = .ok t) :
    j < i ∧ ∃ q, p.plans[j]? = some q ∧ q.ty = t := by
  unfold priorTy at h
  cases hq : (p.plans.take i)[j]? with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    injection h with ht
    have hlt : j < i := by
      have := (List.getElem?_eq_some_iff.mp hq).1
      rw [List.length_take] at this; omega
    have hget : p.plans[j]? = some q := by
      rwa [List.getElem?_take_of_lt hlt] at hq
    exact ⟨hlt,q,hget,ht⟩

theorem eval_bags_lookup {bags : Array Rows} {j : Nat} {out : Rows}
    {f : Rows → Except Code Rows}
    (h : ((match bags[j]? with | some r => Except.ok r | none => Except.error Code.invalid) >>= f) = .ok out) :
    ∃ r, bags[j]? = some r ∧ f r = .ok out := by
  cases hb : bags[j]? with
  | none => rw [hb] at h; cases h
  | some r => rw [hb] at h; exact ⟨r,rfl,h⟩

theorem mapM_lookup_fields {t : TableTy} {ns : List String} {fs : List Field}
    (h : ns.mapM t.lookup = .ok fs) :
    ∀ f ∈ fs, t.fields.find? (·.name == f.name) = some f := by
  induction ns generalizing fs with
  | nil => cases h; intro _ hc; cases hc
  | cons n ns ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨f,hf,h⟩ := ok_bind h
    obtain ⟨rest,hr,h⟩ := ok_bind h
    cases h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|htl
    · unfold TableTy.lookup at hf
      cases hfd : t.fields.find? (·.name == n) with
      | none => rw [hfd] at hf; cases hf
      | some g =>
        rw [hfd] at hf; injection hf with heq; subst heq
        have hn : g.name = n := by have := List.find?_some hfd; simpa using this
        rwa [hn]
    · exact ih hr x htl

theorem zip_self_label_eq {lv : Level} (fs : List Field) :
    ∀ pair ∈ fs.zip fs, lv.keep pair.1.label = lv.keep pair.2.label := by
  induction fs with
  | nil => intro _ hc; cases hc
  | cons f fs ih =>
    intro pair hp
    simp only [List.zip_cons_cons,List.mem_cons] at hp
    rcases hp with rfl|htl
    · rfl
    · exact ih pair htl

theorem zip_map_mem_iff {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) :
    ∀ pair ∈ (xs.map f).zip (xs.map g), ∃ x ∈ xs, pair = (f x,g x) := by
  induction xs with
  | nil => intro _ hc; cases hc
  | cons x xs ih =>
    intro pair hp
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at hp
    rcases hp with rfl|htl
    · exact ⟨x,List.mem_cons_self,rfl⟩
    · obtain ⟨y,hy,heq⟩ := ih pair htl
      exact ⟨y,List.mem_cons_of_mem _ hy,heq⟩

theorem mem_zip_map_pair {α β γ : Type} (xs : List α) (f : α → β) (g : α → γ) {x : α} (hx : x ∈ xs) :
    (f x,g x) ∈ (xs.map f).zip (xs.map g) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons]
    rcases List.mem_cons.mp hx with rfl|htl
    · exact Or.inl rfl
    · exact Or.inr (ih htl)

theorem typed_lookup {p : Program} {bags : Array Rows} {j : Nat} {prev : Plan} {r : Rows}
    (ht : typedBags p bags) (hpj : p.plans[j]? = some prev) (hb : bags[j]? = some r) :
    typedBag prev.ty r := by
  obtain ⟨q,hq,htb⟩ := ht j r hb
  rw [hpj] at hq; injection hq with heq; subst heq; exact htb

theorem clear_within_fwd {L tags : TagSet} {l : Label}
    (h : l.within L = true) : (l.clear tags).within L = true := by
  simp only [Label.within,Label.clear,List.all_eq_true,List.mem_filter] at h ⊢
  intro x hx; exact h x hx.1

theorem valid_summary_aggs {t : TableTy} {reads : List Nat} {aggs : List NamedAgg} {ns : List String} {out : TableTy} {j : Nat}
    (hs : summaryType t reads j ns aggs = .ok out) :
    ∃ kl keys, t.labels ns = .ok kl ∧ ns.mapM t.lookup = .ok keys ∧
      out.membership = (if ns.isEmpty then bottom else t.axes.join kl) ∧
      out.order = (if ns.isEmpty then bottom else t.axes.join kl) ∧
      out.fields.length = (keys.map (fun f : Field => {f with label := f.label.join (t.axes.join kl)}) ++ aggs.map (summaryField t reads j (t.axes.join kl))).length ∧
      (∀ (lv : Level) pair, pair ∈ out.fields.zip (keys.map (fun f : Field => {f with label := f.label.join (t.axes.join kl)}) ++ aggs.map (summaryField t reads j (t.axes.join kl))) →
        lv.keep pair.1.label = lv.keep pair.2.label) ∧
      (∀ x ∈ aggs, ∀ e, x.2.arg = some e → validExpr t.fields e = true) := by
  unfold summaryType at hs
  obtain ⟨_,h1,hs⟩ := ok_bind hs
  obtain ⟨kl,hkl,hs⟩ := ok_bind hs
  obtain ⟨keys,hkeys,hs⟩ := ok_bind hs
  obtain ⟨_,hchk,hs⟩ := ok_bind hs
  simp only [require,List.all_eq_true] at hchk
  split at hchk <;> try cases hchk
  rename_i hall
  cases hs
  refine ⟨kl,keys,hkl,hkeys,by simp [retain],by simp [retain],by simp [retain],fun lv => retain_fields_label_eq lv _ ns,?_⟩
  intro x hx e he
  have hok := hall x hx
  unfold Agg.checkedType at hok
  split at hok
  · rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    simpa [he] using hcond.2
  · cases hok

theorem valid_window_wins {t : TableTy} {reads : List Nat} {i : Nat} {ns : List String} {os : List Order}
    {wins : List NamedWin} {out : TableTy}
    (hw : windowType t reads i ns os wins = .ok out) :
    ∃ kl ol, t.labels ns = .ok kl ∧ t.labels (os.map Order.name) = .ok ol ∧
      out.membership = t.membership ∧ out.order = t.order ∧
      out.fields = t.fields ++ wins.map (windowField t reads i ((t.axes.join kl).join ol)) ∧
      (∀ x ∈ wins, ∀ e, x.2.arg = some e → validExpr t.fields e = true) := by
  unfold windowType at hw
  obtain ⟨_,h1,hw⟩ := ok_bind hw
  obtain ⟨kl,hkl,hw⟩ := ok_bind hw
  obtain ⟨ol,hol,hw⟩ := ok_bind hw
  obtain ⟨_,hchk,hw⟩ := ok_bind hw
  simp only [require,List.all_eq_true] at hchk
  split at hchk <;> try cases hchk
  rename_i hall
  cases hw
  refine ⟨kl,ol,hkl,hol,rfl,rfl,rfl,?_⟩
  intro x hx e he
  have hok := hall x hx
  unfold Win.allowed at hok
  simp only [Bool.and_eq_true] at hok
  simpa [he] using hok.1

theorem deriveType_facts {t : TableTy} {reads : List Nat} {i : Nat} {xs : List NamedExpr} {out : TableTy}
    (hd : deriveType t reads i xs = .ok out) :
    ∃ rawFields,
      out.membership = t.membership ∧ out.order = t.order ∧
      out.fields.length = rawFields.length ∧
      out.names = rawFields.map Field.name ∧
      (∀ (lv : Level) pair, pair ∈ out.fields.zip rawFields → lv.keep pair.1.label = lv.keep pair.2.label) ∧
      (∀ x ∈ xs, validExpr t.fields x.2 = true) ∧
      (∀ f ∈ rawFields,
        match xs.lookup f.name with
        | none => t.fields.find? (·.name == f.name) = some f
        | some e =>
          (identityAssignment f.name e = true → ∃ old, t.fields.find? (·.name == f.name) = some old ∧ old.label = f.label) ∧
          (identityAssignment f.name e = false → f.label = e.label)) := by
  unfold deriveType at hd
  obtain ⟨_,hreq,hd⟩ := ok_bind hd
  simp only [require,Bool.and_eq_true,List.all_eq_true] at hreq
  split at hreq <;> try cases hreq
  rename_i hcond
  obtain ⟨fields,hfs,hd⟩ := ok_bind hd
  cases hd
  refine ⟨fields,by simp [retain],by simp [retain],retain_fields_len _ _,retain_names _ _,
    fun lv => retain_fields_label_eq lv _ _,hcond.2,?_⟩
  intro f hf
  obtain ⟨k,hk,hget⟩ := List.getElem_of_mem hf
  have hstep := mapM_getElem hfs (by rwa [← mapM_length hfs])
  rw [hget] at hstep
  unfold assignedField at hstep
  let nm := (t.names ++ (xs.map Prod.fst).filter (!t.names.contains ·))[k]'(by rwa [← mapM_length hfs])
  change (match xs.lookup nm with
    | none => t.lookup nm
    | some e =>
      if identityAssignment nm e = true then do
        let old ← t.lookup nm
        pure {old with name := nm, ty := e.ty}
      else
        match e with
        | .e _ _ _ _ term =>
          let gen := match term with | .bucket .. => Gen.bucketed | .round .. => .rounded | .un .coarsen _ => .coarsened | _ => .raw
          let g := if e.grain.origins.isEmpty then {e.grain with origins := tableOrigins t reads i} else e.grain
          pure ⟨nm,e.ty,e.label,g,gen⟩) = .ok f at hstep
  cases hlu : xs.lookup nm with
  | none =>
    rw [hlu] at hstep
    unfold TableTy.lookup at hstep
    cases hfd : t.fields.find? (·.name == nm) with
    | none => rw [hfd] at hstep; cases hstep
    | some g =>
      rw [hfd] at hstep; injection hstep with hg; subst hg
      have hgn : g.name = nm := by have := List.find?_some hfd; simpa using this
      rw [hgn,hlu]; exact hfd
  | some e =>
    rw [hlu] at hstep; dsimp only at hstep
    cases hid : identityAssignment nm e with
    | true =>
      rw [hid] at hstep; simp only [↓reduceIte] at hstep
      obtain ⟨old,hold,hstep⟩ := ok_bind hstep
      cases hstep
      simp only [hlu,hid,true_implies,Bool.true_eq_false,false_implies,and_true]
      unfold TableTy.lookup at hold
      cases hfd : t.fields.find? (·.name == nm) with
      | none => rw [hfd] at hold; cases hold
      | some g => rw [hfd] at hold; injection hold with hg; subst hg; exact ⟨g,rfl,rfl⟩
    | false =>
      rw [hid] at hstep; simp only [Bool.false_eq_true,↓reduceIte] at hstep
      cases e with
      | e ty lab fl gr term =>
        cases hstep
        simp only [hlu,hid,Bool.false_eq_true,false_implies,true_implies,true_and]

theorem joinType_facts {k : Kind} {ta tb out : TableTy} {ns : List String}
    (hj : joinType k ta tb ns = .ok out) :
    ∃ la lb, ta.labels ns = .ok la ∧ tb.labels ns = .ok lb ∧
      out.membership = ((ta.axes.join tb.axes).join la).join lb ∧
      out.order = ((ta.axes.join tb.axes).join la).join lb ∧
      out.fields = canonicalizeFields (joinFields k ta tb ns (((ta.axes.join tb.axes).join la).join lb)) := by
  unfold joinType at hj
  obtain ⟨_,h1,hj⟩ := ok_bind hj
  obtain ⟨la,hla,hj⟩ := ok_bind hj
  obtain ⟨lb,hlb,hj⟩ := ok_bind hj
  obtain ⟨_,h2,hj⟩ := ok_bind hj
  obtain ⟨_,h3,hj⟩ := ok_bind hj
  cases hj
  exact ⟨la,lb,hla,hlb,rfl,rfl,rfl⟩

theorem longerType_facts {t out : TableTy} {reads : List Nat} {i : Nat} {cols : List String} {n v : String}
    (hl : longerType t reads i cols n v = .ok out) :
    ∃ (first : Field) (cl : Label) (g : ColGrain),
      t.labels cols = .ok cl ∧
      out.membership = t.membership ∧ out.order = t.order ∧
      out.fields.length = ((t.fields.filter fun f => !cols.contains f.name) ++
        [Field.mk n ⟨.text,false⟩ bottom ⟨.current,tableOrigins t reads i⟩ .raw,Field.mk v first.ty cl g .raw]).length ∧
      (∀ (lv : Level) pair, pair ∈ out.fields.zip ((t.fields.filter fun f => !cols.contains f.name) ++
        [Field.mk n ⟨.text,false⟩ bottom ⟨.current,tableOrigins t reads i⟩ .raw,Field.mk v first.ty cl g .raw]) →
        lv.keep pair.1.label = lv.keep pair.2.label) := by
  unfold longerType at hl
  cases hhd : cols.head? with
  | none => rw [hhd] at hl; cases hl
  | some c =>
    rw [hhd] at hl; dsimp only at hl
    obtain ⟨first,hfirst,hl⟩ := ok_bind hl
    obtain ⟨stacked,hstacked,hl⟩ := ok_bind hl
    obtain ⟨_,hreq,hl⟩ := ok_bind hl
    obtain ⟨cl,hcl,hl⟩ := ok_bind hl
    cases hl
    let g := stacked.foldl (fun g f => g.merge f.grain) {first.grain with risk := .nonAdditive}
    let kept := (t.fields.filter fun f => !cols.contains f.name).map fun f => {f with grain := f.grain.fan}
    let rawFs := (t.fields.filter fun f => !cols.contains f.name) ++
      [Field.mk n ⟨.text,false⟩ bottom ⟨.current,tableOrigins t reads i⟩ .raw,Field.mk v first.ty cl g .raw]
    let fields := kept ++ [Field.mk n ⟨.text,false⟩ bottom ⟨.current,tableOrigins t reads i⟩ .raw,Field.mk v first.ty cl g .raw]
    refine ⟨first,cl,g,hcl,by simp [retain],by simp [retain],by simp [retain],?_⟩
    intro lv pair hp
    have h1 : ∀ (xs : List Field), ∀ p ∈ (xs.map fun f => {f with grain := f.grain.fan}).zip xs,
        lv.keep p.1.label = lv.keep p.2.label := by
      intro xs
      induction xs with
      | nil => intro _ hc; cases hc
      | cons x xs ih =>
        intro p hpx; simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at hpx
        rcases hpx with rfl|htl
        · rfl
        · exact ih p htl
    have hlab_mid : ∀ p ∈ fields.zip rawFs, lv.keep p.1.label = lv.keep p.2.label := by
      intro p hpf
      simp only [fields,rawFs] at hpf
      rw [List.zip_append (by simp [kept])] at hpf
      rcases List.mem_append.mp hpf with hL|hR
      · exact h1 _ p hL
      · exact zip_self_label_eq _ p hR
    have hret_zip : ∀ (as bs : List Field) (f : Field → Field), as.length = bs.length → (∀ x, (f x).label = x.label) →
        (∀ p ∈ as.zip bs, lv.keep p.1.label = lv.keep p.2.label) →
        ∀ p ∈ (as.map f).zip bs, lv.keep p.1.label = lv.keep p.2.label := by
      intro as
      induction as with
      | nil => intro bs _ _ _ _ p hp; cases bs <;> cases hp
      | cons a as ih =>
        intro bs f hlen hf hab p hp
        cases bs with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.length_cons,Nat.succ.injEq] at hlen
          simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at hp
          rcases hp with rfl|htl
          · rw [hf a]; exact hab (a,b) List.mem_cons_self
          · exact ih bs f hlen hf (fun q hq => hab q (List.mem_cons_of_mem _ hq)) p htl
    let rf : Field → Field := fun f =>
      {f with grain := ⟨f.grain.risk,orderedOrigins (f.grain.origins.map fun o =>
        if subsetNames o.determinant (kept.map Field.name) then o else ⟨o.plan,o.stream,[]⟩)⟩}
    simp only [retain] at hp
    exact hret_zip fields rawFs rf (by simp [fields,rawFs,kept]) (fun _ => rfl) hlab_mid pair hp

theorem widerType_facts {t out : TableTy} {n v : String} {cols : List String}
    (hw : widerType t n v cols = .ok out) :
    ∃ nf vf kl, t.lookup n = .ok nf ∧ t.lookup v = .ok vf ∧
      t.labels ((t.fields.filter fun f => f.name != n && f.name != v).map Field.name) = .ok kl ∧
      out.membership = (t.axes.join kl).join nf.label ∧
      out.order = (t.axes.join kl).join nf.label ∧
      out.fields.length =
        ((t.fields.filter fun f : Field => f.name != n && f.name != v).map (fun f : Field => {f with label := f.label.join ((t.axes.join kl).join nf.label)}) ++
        cols.map (fun c => Field.mk c ⟨vf.ty.base,true⟩ (vf.label.join ((t.axes.join kl).join nf.label)) vf.grain .raw)).length ∧
      (∀ (lv : Level) pair, pair ∈ out.fields.zip
        ((t.fields.filter fun f : Field => f.name != n && f.name != v).map (fun f : Field => {f with label := f.label.join ((t.axes.join kl).join nf.label)}) ++
        cols.map (fun c => Field.mk c ⟨vf.ty.base,true⟩ (vf.label.join ((t.axes.join kl).join nf.label)) vf.grain .raw)) →
        lv.keep pair.1.label = lv.keep pair.2.label) := by
  unfold widerType at hw
  obtain ⟨nf,hnf,hw⟩ := ok_bind hw
  obtain ⟨vf,hvf,hw⟩ := ok_bind hw
  obtain ⟨_,h1,hw⟩ := ok_bind hw
  obtain ⟨kl,hkl,hw⟩ := ok_bind hw
  cases hw
  exact ⟨nf,vf,kl,hnf,hvf,hkl,by simp [retain],by simp [retain],by simp [retain],fun lv => retain_fields_label_eq lv _ _⟩

theorem suppressionType_facts {p : Program} {prev basePlan : Plan} {c : Context} {ts co : TagSet}
    {k base : Nat} {person : String} {drop : Bool} {cols : Option (List String)}
    {ns : List String} {aggs : List NamedAgg} {res : TableTy}
    (hsum : prev.op = .summarize base ns aggs)
    (hin : p.plans[base]? = some basePlan)
    (h : suppressionType p prev c ts co k person drop cols = .ok res) :
    res.fields = (prev.ty.fields.map (suppressedField drop cols aggs co ts (prev.ty.all.join basePlan.ty.all))).map Prod.fst ∧
    res.order = (if !drop then prev.ty.order else prev.ty.order.join (prev.ty.all.join basePlan.ty.all)) ∧
    (ts = [] → res.membership = if !drop then prev.ty.membership else prev.ty.membership.join (prev.ty.all.join basePlan.ty.all)) := by
  unfold suppressionType at h
  simp only [hsum,hin,Option.map_some] at h
  obtain ⟨_,hfp,h⟩ := ok_bind h
  obtain ⟨_,hreq,h⟩ := ok_bind h
  have hdo : (do
      let d := prev.ty.all.join basePlan.ty.all
      let changes := prev.ty.fields.map (suppressedField drop cols aggs co ts d)
      let eligible := changes.foldl (fun (l : Label) (pair : Field × Label) => l.join pair.2) bottom
      let out := {prev.ty with fields := changes.map Prod.fst}
      if !drop then return ← authorize ts eligible out
      let out := {out with membership := prev.ty.membership.join d,order := prev.ty.order.join d}
      if (← out.labels ns).tags.any ts.contains then return ← authorize ts eligible out
      authorize ts (eligible.join out.membership) {out with membership := out.membership.clear ts}) = .ok res := by
    cases cols with
    | none =>
      obtain ⟨_,hco,h⟩ := ok_bind h; exact h
    | some names =>
      obtain ⟨_,hc1,h⟩ := ok_bind h
      obtain ⟨_,hc2,h⟩ := ok_bind h
      obtain ⟨_,hco,h⟩ := ok_bind h; exact h
  cases drop with
  | false =>
    simp only [Bool.not_false,↓reduceIte,authorize] at hdo ⊢
    split at hdo <;> try cases hdo
    exact ⟨rfl,rfl,fun _ => rfl⟩
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte] at hdo ⊢
    obtain ⟨lns,hlns,hdo⟩ := ok_bind hdo
    split at hdo
    · unfold authorize at hdo; split at hdo <;> try cases hdo
      exact ⟨rfl,rfl,fun _ => rfl⟩
    · unfold authorize at hdo; split at hdo <;> try cases hdo
      refine ⟨rfl,rfl,fun hts => ?_⟩
      subst hts; cases (prev.ty.membership.join (prev.ty.all.join basePlan.ty.all)); simp [Label.clear]

theorem suppress_step_low {L : TagSet} {p : Program} {ctx : Context} {i j k : Nat}
    {person : String} {drop : Bool} {cols : Option (List String)} {tags : TagSet}
    {qty raw before : TableTy} {prev : Plan}
    {bags₁ bags₂ : Array Rows} {out₁ out₂ : Rows}
    (ht₁ : typedBags p bags₁) (ht₂ : typedBags p bags₂)
    (hprev : ∀ m (pr : Plan) r₁ r₂, m < i → p.plans[m]? = some pr →
      bags₁[m]? = some r₁ → bags₂[m]? = some r₂ → lowTable L pr.ty r₁ r₂)
    (hj : j < i) (hpj : p.plans[j]? = some prev)
    (hchk_j : inferPlan p j prev.op (some ctx) = .ok prev.ty)
    (hsup : suppressionType p prev ctx tags ((ctx.coarser.lookup i).getD []) k person drop cols = .ok raw)
    (hbase : suppressionType p prev {ctx with approvals := [], coarser := []} [] [] k person drop cols = .ok before)
    (hfs : qty.fields = raw.fields) (ho : qty.order = raw.order)
    (hnew : newlyVisible L before qty = false)
    (ev₁ : suppress p bags₁ j k person drop cols = .ok out₁)
    (ev₂ : suppress p bags₂ j k person drop cols = .ok out₂) :
    lowTable L qty out₁ out₂ := by
  intro hmo
  obtain ⟨hbm,hbf⟩ := newlyVisible_false_fields hnew hmo
  unfold suppress at ev₁ ev₂
  simp only [hpj] at ev₁ ev₂
  cases hsum : prev.op with
  | summarize base ns aggs =>
    simp only [hsum] at ev₁ ev₂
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
              obtain ⟨hpre_f,_,hpre_m⟩ := suppressionType_facts hsum hin hbase
              have hpre_m' := hpre_m rfl
              rw [hpre_m'] at hbm
              have hno : ∀ f ∈ prev.ty.fields,
                  (suppressedField drop cols aggs ((ctx.coarser.lookup i).getD []) tags (prev.ty.all.join basePlan.ty.all) f).1.label.within L = true →
                  (suppressedField drop cols aggs [] [] (prev.ty.all.join basePlan.ty.all) f).1.label.within L = true := by
                intro f hfm hsf
                have hmem_z : ((suppressedField drop cols aggs [] [] (prev.ty.all.join basePlan.ty.all) f).1,
                    (suppressedField drop cols aggs ((ctx.coarser.lookup i).getD []) tags (prev.ty.all.join basePlan.ty.all) f).1) ∈
                    before.fields.zip qty.fields := by
                  rw [hpre_f,hfs,hraw_f,List.map_map,List.map_map]
                  exact mem_zip_map_pair prev.ty.fields _ _ hfm
                exact hbf _ hmem_z hsf
              exact evalPlan_suppress_nonnew (typed_lookup ht₁ hpj hbs₁) (typed_lookup ht₂ hpj hbs₂)
                (typed_lookup ht₁ hin hbb₁) (typed_lookup ht₂ hin hbb₂)
                (hprev j prev sum₁ sum₂ hj hpj hbs₁ hbs₂) (hprev base basePlan base₁ base₂ (by omega) hin hbb₁ hbb₂)
                hbm (ho.trans hraw_o) (hfs.trans hraw_f) hno
                (fun hs hb => by subst hs; subst hb; rw [hfl₁] at hfl₂; exact Except.ok.inj hfl₂) hmo
  | _ => simp [hsum] at ev₁

end DanaCore
