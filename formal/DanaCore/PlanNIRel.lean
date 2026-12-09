import DanaCore.PlanNI

namespace DanaCore

theorem projTable_longer (lv : Level) {t out : TableTy} {cols : List String} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hm : out.membership = t.membership) (ho : out.order = t.order)
    (i : Nat) (n v : String) (first : Field) (cl : Label) (g : ColGrain)
    (hcl : t.labels cols = .ok cl)
    (hl : out.fields.length = ((t.fields.filter fun f : Field => !cols.contains f.name) ++
      [Field.mk n ⟨.text,false⟩ bottom ⟨.current,[⟨i,0,[]⟩]⟩ .raw,Field.mk v first.ty cl g .raw]).length)
    (hlab : ∀ pair ∈ out.fields.zip ((t.fields.filter fun f : Field => !cols.contains f.name) ++
      [Field.mk n ⟨.text,false⟩ bottom ⟨.current,[⟨i,0,[]⟩]⟩ .raw,Field.mk v first.ty cl g .raw]),
      lv.keep pair.1.label = lv.keep pair.2.label)
    (prev : projTable lv t a b) :
    projTable lv out (longer t cols a) (longer t cols b) := by
  have hrow : ∀ r₁ r₂, r₁.length = t.fields.length → r₂.length = t.fields.length →
      projRow lv t.fields r₁ = projRow lv t.fields r₂ →
      ∀ c ∈ cols,
        projRow lv out.fields (project t.names (t.names.filter (!cols.contains ·)) r₁ ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r₁) =
        projRow lv out.fields (project t.names (t.names.filter (!cols.contains ·)) r₂ ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r₂) := by
    intro r₁ r₂ hl₁ hl₂ eq c hc
    let kept := t.fields.filter (fun f => !cols.contains f.name)
    have hkept_names : kept.map Field.name = t.names.filter (!cols.contains ·) := by
      simp only [kept,TableTy.names,List.filter_map]; rfl
    have hkept_sub : ∀ f ∈ kept, t.fields.find? (·.name == f.name) = some f := fun f hm =>
      lookup_find_nodup ht₁.1 (List.mem_filter.mp hm).1
    have hkept_len : ∀ r, r.length = t.fields.length →
        (project t.names (t.names.filter (!cols.contains ·)) r).length = kept.length := by
      intro r hr
      rw [← hkept_names]
      have aux : ∀ fs : List Field, (∀ f ∈ fs, t.fields.find? (·.name == f.name) = some f) →
          (project t.names (fs.map Field.name) r).length = fs.length := by
        intro fs hfs
        induction fs with
        | nil => simp [project]
        | cons f rest ih =>
          have hf' := hfs f List.mem_cons_self
          have hex : f.name ∈ t.names := List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some hf',rfl⟩
          obtain ⟨w,hw⟩ := lookup_some_of_mem hr hex
          simp only [project,TableTy.names,List.map_cons,List.filterMap_cons,hw,List.length_cons,Nat.succ.injEq]
          exact ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
      exact aux kept hkept_sub
    rw [projRow_congr_labels lv hl hlab,projRow_congr_labels lv hl hlab]
    rw [List.append_assoc,List.append_assoc]
    rw [projRow_append lv (hkept_len r₁ hl₁),projRow_append lv (hkept_len r₂ hl₂)]
    congr 1
    · rw [← hkept_names]
      exact projRow_project_fields lv hkept_sub hl₁ hl₂ eq
    · obtain ⟨fc,hfc⟩ := labels_member_found hcl c hc
      have hname : fc.name = c := by have := List.find?_some hfc; simpa using this
      have hmemc : c ∈ t.names := List.mem_map.mpr ⟨fc,List.mem_of_find?_eq_some hfc,hname⟩
      obtain ⟨w₁,hl1⟩ := lookup_some_of_mem hl₁ hmemc
      obtain ⟨w₂,hl2⟩ := lookup_some_of_mem hl₂ hmemc
      simp only [project,TableTy.names,List.filterMap_cons,List.filterMap_nil,hl1,hl2,List.cons_append,List.nil_append,
        projRow,List.zip_cons_cons,List.zip_nil_right,lv.keep_bot,↓reduceIte,List.cons.injEq,true_and]
      cases hkc : lv.keep cl with
      | false => simp
      | true =>
        have fck := lv.keep_labels hcl hkc c hc fc hfc
        have lk := projRow_lookup lv hl₁ hl₂ eq hfc fck
        rw [hl1,hl2] at lk; cases lk; simp
  have hflat : ∀ r₁ r₂, r₁.length = t.fields.length → r₂.length = t.fields.length →
      projRow lv t.fields r₁ = projRow lv t.fields r₂ →
      (cols.map fun c => project t.names (t.names.filter (!cols.contains ·)) r₁ ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r₁).map (projRow lv out.fields) =
      (cols.map fun c => project t.names (t.names.filter (!cols.contains ·)) r₂ ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r₂).map (projRow lv out.fields) := by
    intro r₁ r₂ hl₁ hl₂ eq
    simp only [List.map_map]
    exact List.map_congr_left fun c hc => hrow r₁ r₂ hl₁ hl₂ eq c hc
  unfold projTable at prev ⊢
  unfold longer
  rw [hm,ho]
  intro hmem
  have prev := prev hmem
  split
  · rename_i hord; simp only [hord,↓reduceIte] at prev
    simp only [List.map_flatMap]
    have aux : ∀ xs ys : Rows,
        (∀ r ∈ xs, r.length = t.fields.length) → (∀ r ∈ ys, r.length = t.fields.length) →
        xs.map (projRow lv t.fields) = ys.map (projRow lv t.fields) →
        xs.flatMap (fun r => (cols.map fun c => project t.names (t.names.filter (!cols.contains ·)) r ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r).map (projRow lv out.fields)) =
        ys.flatMap (fun r => (cols.map fun c => project t.names (t.names.filter (!cols.contains ·)) r ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r).map (projRow lv out.fields)) := by
      intro xs
      induction xs with
      | nil => intro ys _ _ heq; cases ys <;> simp at heq ⊢
      | cons x xs ih =>
        intro ys hx hy heq
        cases ys with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.map_cons,List.cons.injEq] at heq
          simp only [List.flatMap_cons]
          rw [hflat x y (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1,
            ih ys (fun r hr => hx r (List.mem_cons_of_mem _ hr)) (fun r hr => hy r (List.mem_cons_of_mem _ hr)) heq.2]
    exact aux a b (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) prev
  · rename_i hnord; simp only [hnord] at prev
    simp only [List.map_flatMap]
    have hp := map_perm_of_agree (projRow lv t.fields) (projRow lv t.fields)
      (fun r => (cols.map fun c => project t.names (t.names.filter (!cols.contains ·)) r ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r).map (projRow lv out.fields))
      (fun r => (cols.map fun c => project t.names (t.names.filter (!cols.contains ·)) r ++ [⟨⟨.text,false⟩,.text c⟩] ++ project t.names [c] r).map (projRow lv out.fields))
      prev fun x hx y hy eq => hflat x y (ht₁.2 x hx).1 (ht₂.2 y hy).1 eq
    rw [List.flatMap_def,List.flatMap_def]
    exact hp.flatten

theorem projRow_canonicalize (lv : Level) (fs : List Field) (row : List Value) :
    projRow lv (canonicalizeFields fs) row = projRow lv fs row := by
  unfold canonicalizeFields
  generalize distinctStreams fs = streams
  induction fs generalizing row with
  | nil => simp [projRow]
  | cons f fs ih =>
    cases row with
    | nil => simp [projRow]
    | cons v vs =>
      simp only [List.map_cons,projRow,List.zip_cons_cons,List.filterMap_cons,canonicalizeField]
      unfold projRow at ih
      rw [ih vs]

theorem projTable_join (lv : Level) {k : Kind} {ta tb out : TableTy} {ns : List String}
    {la lb : Label} {a₁ a₂ b₁ b₂ : Rows}
    (hta₁ : typedBag ta a₁) (hta₂ : typedBag ta a₂)
    (htb₁ : typedBag tb b₁) (htb₂ : typedBag tb b₂)
    (hm : out.membership = ((ta.axes.join tb.axes).join la).join lb)
    (ho : out.order = ((ta.axes.join tb.axes).join la).join lb)
    (hf : out.fields = canonicalizeFields (joinFields k ta tb ns (((ta.axes.join tb.axes).join la).join lb)))
    (hla : ta.labels ns = .ok la) (hlb : tb.labels ns = .ok lb)
    (pa : projTable lv ta a₁ a₂) (pb : projTable lv tb b₁ b₂) :
    projTable lv out (a₁.flatMap (joinRow k ta tb ns b₁)) (a₂.flatMap (joinRow k ta tb ns b₂)) := by
  unfold projTable at pa pb ⊢
  rw [hm,ho]
  intro hd
  simp only [hd,↓reduceIte]
  have hd' := hd
  simp only [TableTy.axes,lv.keep_join_iff] at hd'
  obtain ⟨⟨⟨⟨hama,haoa⟩,⟨hbma,hboa⟩⟩,hka⟩,hkb⟩ := hd'
  have pa := pa hama; simp only [haoa,↓reduceIte] at pa
  have pb := pb hbma; simp only [hboa,↓reduceIte] at pb
  have hmatch : ∀ x₁ x₂ y₁ y₂,
      x₁.length = ta.fields.length → x₂.length = ta.fields.length →
      y₁.length = tb.fields.length → y₂.length = tb.fields.length →
      projRow lv ta.fields x₁ = projRow lv ta.fields x₂ →
      projRow lv tb.fields y₁ = projRow lv tb.fields y₂ →
      matchesOn ta.names tb.names ns x₁ y₁ = matchesOn ta.names tb.names ns x₂ y₂ := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ ex ey
    unfold matchesOn
    rw [projRow_project lv hla hka hx₁ hx₂ ex,projRow_project lv hlb hkb hy₁ hy₂ ey]
  have hleft_weaken : ∀ fs : List Field,
      fs.length = (fs.map (leftJoinField tb (nextStream ta) ns (ta.grain.covers ns) (tb.grain.covers ns))).length ∧
      ∀ pair ∈ fs.zip (fs.map (leftJoinField tb (nextStream ta) ns (ta.grain.covers ns) (tb.grain.covers ns))),
        lv.keep pair.2.label = true → lv.keep pair.1.label = true := by
    intro fs
    refine ⟨by simp,?_⟩
    induction fs with
    | nil => intro pair hp; cases hp
    | cons f rest ih =>
      intro pair hp
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at hp
      rcases hp with rfl|ht
      · unfold leftJoinField; dsimp only
        split
        · cases tb.lookup f.name
          · intro h; exact h
          · simp only [lv.keep_join_iff]; intro h; exact h.1
        · intro h; exact h
      · exact ih pair ht
  have hrest_sub : ∀ f ∈ tb.fields.filter (fun f => !ns.contains f.name), tb.fields.find? (·.name == f.name) = some f :=
    fun f hm => lookup_find_nodup htb₁.1 (List.mem_filter.mp hm).1
  have hjoined : ∀ x₁ x₂ p₁ p₂,
      x₁.length = ta.fields.length → x₂.length = ta.fields.length →
      (∀ y, p₁ = some y → y.length = tb.fields.length) →
      (∀ y, p₂ = some y → y.length = tb.fields.length) →
      projRow lv ta.fields x₁ = projRow lv ta.fields x₂ →
      (match p₁,p₂ with | none,none => True | some y₁,some y₂ => k ≠ .semi ∧ k ≠ .anti ∧ projRow lv tb.fields y₁ = projRow lv tb.fields y₂ | _,_ => False) →
      projRow lv out.fields (joined k tb ns x₁ p₁) = projRow lv out.fields (joined k tb ns x₂ p₂) := by
    intro x₁ x₂ p₁ p₂ hx₁ hx₂ hp₁ hp₂ ex ep
    rw [hf,projRow_canonicalize,projRow_canonicalize]; unfold joinFields
    by_cases hsa : (k == .semi || k == .anti) = true
    · simp only [hsa,↓reduceIte]
      have hnout : k.outer = false := by cases k <;> simp [Kind.outer] at hsa ⊢
      cases p₁ <;> cases p₂ <;> try exact False.elim ep
      · simp [joined,hnout,ex]
      · cases k <;> simp at hsa ep
    · simp only [hsa,Bool.false_eq_true,↓reduceIte]
      obtain ⟨hlf,hwf⟩ := hleft_weaken ta.fields
      have ex' := projRow_weaken lv hlf hx₁ hx₂ hwf ex
      cases p₁ with
      | none =>
        cases p₂ with
        | some _ => exact False.elim ep
        | none =>
          unfold joined; dsimp only
          split
          · rw [projRow_append lv (hx₁.trans hlf),projRow_append lv (hx₂.trans hlf),ex']
          · rw [← List.append_nil x₁,← List.append_nil x₂]
            rw [projRow_append lv (hx₁.trans hlf),projRow_append lv (hx₂.trans hlf),ex']
      | some y₁ =>
        cases p₂ with
        | none => exact False.elim ep
        | some y₂ =>
          unfold joined; dsimp only
          rw [projRow_append lv (hx₁.trans hlf),projRow_append lv (hx₂.trans hlf),ex']
          congr 1
          have hy₁ := hp₁ y₁ rfl
          have hy₂ := hp₂ y₂ rfl
          let rest := tb.fields.filter fun f => !ns.contains f.name
          have hpr := projRow_project_fields lv hrest_sub hy₁ hy₂ ep.2.2
          have hpr_len : ∀ r, r.length = tb.fields.length →
              (project tb.names (rest.map Field.name) r).length = rest.length := by
            intro r hr
            have aux : ∀ fs : List Field, (∀ f ∈ fs, tb.fields.find? (·.name == f.name) = some f) →
                (project tb.names (fs.map Field.name) r).length = fs.length := by
              intro fs hfs
              induction fs with
              | nil => simp [project]
              | cons f gs ih =>
                have hf' := hfs f List.mem_cons_self
                have hex : f.name ∈ tb.names := List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some hf',rfl⟩
                obtain ⟨w,hw⟩ := lookup_some_of_mem hr hex
                simp only [project,TableTy.names,List.map_cons,List.filterMap_cons,hw,List.length_cons,Nat.succ.injEq]
                exact ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
            exact aux rest hrest_sub
          have hrf_step : ∀ (fs : List Field) (vs₁ vs₂ : List Value),
              vs₁.length = fs.length → vs₂.length = fs.length →
              projRow lv fs vs₁ = projRow lv fs vs₂ →
              projRow lv (fs.map (rightJoinField (nextStream ta) k.outer (ta.grain.covers ns) (((ta.axes.join tb.axes).join la).join lb)))
                (if k.outer then vs₁.map (fun v => {v with ty := ⟨v.ty.base,true⟩}) else vs₁) =
              projRow lv (fs.map (rightJoinField (nextStream ta) k.outer (ta.grain.covers ns) (((ta.axes.join tb.axes).join la).join lb)))
                (if k.outer then vs₂.map (fun v => {v with ty := ⟨v.ty.base,true⟩}) else vs₂) := by
            intro fs
            induction fs with
            | nil => intro vs₁ vs₂ _ _ _; cases k.outer <;> simp [projRow]
            | cons f fs ih =>
              intro vs₁ vs₂ h1 h2 heq
              cases vs₁ with
              | nil => simp at h1
              | cons v₁ vs₁ =>
                cases vs₂ with
                | nil => simp at h2
                | cons v₂ vs₂ =>
                  simp only [projRow,List.zip_cons_cons,List.filterMap_cons] at heq
                  have tailEq : projRow lv fs vs₁ = projRow lv fs vs₂ := by
                    cases hk : lv.keep f.label <;> simp [hk] at heq
                    · exact heq
                    · exact heq.2
                  have iht := ih vs₁ vs₂ (by simpa using h1) (by simpa using h2) tailEq
                  cases hout : k.outer with
                  | false =>
                    simp only [hout,Bool.false_eq_true,↓reduceIte] at iht ⊢
                    unfold projRow at iht
                    simp only [projRow,List.map_cons,List.zip_cons_cons,List.filterMap_cons,rightJoinField]
                    cases hk : lv.keep f.label <;> simp only [hk,Bool.false_eq_true,↓reduceIte] at heq ⊢
                    · exact iht
                    · simp only [List.cons.injEq] at heq ⊢; exact ⟨heq.1,iht⟩
                  | true =>
                    simp only [hout,↓reduceIte] at iht ⊢
                    unfold projRow at iht
                    simp only [projRow,List.map_cons,List.zip_cons_cons,List.filterMap_cons,rightJoinField,↓reduceIte]
                    rw [lv.keep_join,hd,Bool.and_true]
                    cases hk : lv.keep f.label <;> simp only [hk,Bool.false_eq_true,↓reduceIte] at heq ⊢
                    · exact iht
                    · simp only [List.cons.injEq] at heq ⊢; exact ⟨by rw [heq.1],iht⟩
          exact hrf_step rest _ _ (hpr_len y₁ hy₁) (hpr_len y₂ hy₂) hpr
  have hjr : ∀ x₁ x₂, x₁.length = ta.fields.length → x₂.length = ta.fields.length →
      projRow lv ta.fields x₁ = projRow lv ta.fields x₂ →
      (joinRow k ta tb ns b₁ x₁).map (projRow lv out.fields) =
      (joinRow k ta tb ns b₂ x₂).map (projRow lv out.fields) := by
    intro x₁ x₂ hx₁ hx₂ ex
    unfold joinRow
    simp only [List.map_map]
    have hhits : ∀ ys₁ ys₂ : Rows,
        (∀ y ∈ ys₁, y.length = tb.fields.length) → (∀ y ∈ ys₂, y.length = tb.fields.length) →
        ys₁.map (projRow lv tb.fields) = ys₂.map (projRow lv tb.fields) →
        (ys₁.filter (matchesOn ta.names tb.names ns x₁)).map (projRow lv tb.fields) =
        (ys₂.filter (matchesOn ta.names tb.names ns x₂)).map (projRow lv tb.fields) ∧
        (∀ y ∈ ys₁.filter (matchesOn ta.names tb.names ns x₁), y.length = tb.fields.length) ∧
        (∀ y ∈ ys₂.filter (matchesOn ta.names tb.names ns x₂), y.length = tb.fields.length) := by
      intro ys₁
      induction ys₁ with
      | nil => intro ys₂ _ _ heq; cases ys₂ <;> simp at heq ⊢
      | cons y₁ ys₁ ih =>
        intro ys₂ hy₁ hy₂ heq
        cases ys₂ with
        | nil => simp at heq
        | cons y₂ ys₂ =>
          simp only [List.map_cons,List.cons.injEq] at heq
          have hm' := hmatch x₁ x₂ y₁ y₂ hx₁ hx₂ (hy₁ y₁ List.mem_cons_self) (hy₂ y₂ List.mem_cons_self) ex heq.1
          obtain ⟨ih1,ih2,ih3⟩ := ih ys₂ (fun y hy => hy₁ y (List.mem_cons_of_mem _ hy))
            (fun y hy => hy₂ y (List.mem_cons_of_mem _ hy)) heq.2
          simp only [List.filter_cons,hm']
          cases matchesOn ta.names tb.names ns x₂ y₂ with
          | false => exact ⟨ih1,ih2,ih3⟩
          | true =>
            refine ⟨by simp [heq.1,ih1],?_,?_⟩
            · intro y hy
              rcases List.mem_cons.mp hy with rfl|ht
              · exact hy₁ _ List.mem_cons_self
              · exact ih2 y ht
            · intro y hy
              rcases List.mem_cons.mp hy with rfl|ht
              · exact hy₂ _ List.mem_cons_self
              · exact ih3 y ht
    obtain ⟨hfeq,hfl₁,hfl₂⟩ := hhits b₁ b₂ (fun y hy => (htb₁.2 y hy).1) (fun y hy => (htb₂.2 y hy).1) pb
    have hlen : (b₁.filter (matchesOn ta.names tb.names ns x₁)).length =
        (b₂.filter (matchesOn ta.names tb.names ns x₂)).length := by
      have := congrArg List.length hfeq; simpa using this
    have hemp : (b₁.filter (matchesOn ta.names tb.names ns x₁)).isEmpty =
        (b₂.filter (matchesOn ta.names tb.names ns x₂)).isEmpty := by
      cases h1 : b₁.filter (matchesOn ta.names tb.names ns x₁) <;>
        cases h2 : b₂.filter (matchesOn ta.names tb.names ns x₂) <;> simp [h1,h2] at hlen ⊢
    by_cases hks : k = .semi
    · subst hks; unfold joinPartners; simp only [hemp]
      cases (b₂.filter (matchesOn ta.names tb.names ns x₂)).isEmpty <;> simp
      exact hjoined x₁ x₂ none none hx₁ hx₂ (by simp) (by simp) ex trivial
    · by_cases hka' : k = .anti
      · subst hka'; unfold joinPartners; simp only [hemp]
        cases (b₂.filter (matchesOn ta.names tb.names ns x₂)).isEmpty <;> simp
        exact hjoined x₁ x₂ none none hx₁ hx₂ (by simp) (by simp) ex trivial
      · have hjp : ∀ hs : Rows, joinPartners k hs =
            if k.outer && hs.isEmpty then [none] else hs.map some := by
          intro hs; cases k <;> first | exact absurd rfl hks | exact absurd rfl hka' | rfl
        rw [hjp,hjp,hemp]
        split
        · simp; exact hjoined x₁ x₂ none none hx₁ hx₂ (by simp) (by simp) ex trivial
        · simp only [List.map_map]
          have aux : ∀ hs₁ hs₂ : Rows,
              (∀ y ∈ hs₁, y.length = tb.fields.length) → (∀ y ∈ hs₂, y.length = tb.fields.length) →
              hs₁.map (projRow lv tb.fields) = hs₂.map (projRow lv tb.fields) →
              hs₁.map (fun y => projRow lv out.fields (joined k tb ns x₁ (some y))) =
              hs₂.map (fun y => projRow lv out.fields (joined k tb ns x₂ (some y))) := by
            intro hs₁
            induction hs₁ with
            | nil => intro hs₂ _ _ heq; cases hs₂ <;> simp at heq ⊢
            | cons u us ih =>
              intro hs₂ hu hv heq
              cases hs₂ with
              | nil => simp at heq
              | cons v vs =>
                simp only [List.map_cons,List.cons.injEq] at heq ⊢
                exact ⟨hjoined x₁ x₂ (some u) (some v) hx₁ hx₂
                    (fun y hy => by cases hy; exact hu u List.mem_cons_self)
                    (fun y hy => by cases hy; exact hv v List.mem_cons_self) ex ⟨hks,hka',heq.1⟩,
                  ih vs (fun y hy => hu y (List.mem_cons_of_mem _ hy))
                    (fun y hy => hv y (List.mem_cons_of_mem _ hy)) heq.2⟩
          exact aux _ _ hfl₁ hfl₂ hfeq
  simp only [List.map_flatMap]
  have outer : ∀ xs₁ xs₂ : Rows,
      (∀ x ∈ xs₁, x.length = ta.fields.length) → (∀ x ∈ xs₂, x.length = ta.fields.length) →
      xs₁.map (projRow lv ta.fields) = xs₂.map (projRow lv ta.fields) →
      xs₁.flatMap (fun x => (joinRow k ta tb ns b₁ x).map (projRow lv out.fields)) =
      xs₂.flatMap (fun x => (joinRow k ta tb ns b₂ x).map (projRow lv out.fields)) := by
    intro xs₁
    induction xs₁ with
    | nil => intro xs₂ _ _ heq; cases xs₂ <;> simp at heq ⊢
    | cons x₁ xs₁ ih =>
      intro xs₂ hx₁ hx₂ heq
      cases xs₂ with
      | nil => simp at heq
      | cons x₂ xs₂ =>
        simp only [List.map_cons,List.cons.injEq] at heq
        simp only [List.flatMap_cons]
        rw [hjr x₁ x₂ (hx₁ x₁ List.mem_cons_self) (hx₂ x₂ List.mem_cons_self) heq.1,
          ih xs₂ (fun x hx => hx₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => hx₂ x (List.mem_cons_of_mem _ hx)) heq.2]
  exact outer a₁ a₂ (fun x hx => (hta₁.2 x hx).1) (fun x hx => (hta₂.2 x hx).1) pa

theorem validatePivot_eq (lv : Level) {t : TableTy} {n : String} {nf : Field} {cols : List String}
    {kl : Label} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hn : t.fields.find? (·.name == n) = some nf)
    (hkl : t.labels (t.names.filter fun x => x != n && x != v) = .ok kl)
    (hkn : lv.keep nf.label = true) (hkk : lv.keep kl = true)
    (eq : a.map (projRow lv t.fields) = b.map (projRow lv t.fields)) :
    ∀ seen, validatePivot t n (t.names.filter fun x => x != n && x != v) cols a seen =
      validatePivot t n (t.names.filter fun x => x != n && x != v) cols b seen := by
  have aux : ∀ (xs ys : Rows),
      (∀ r ∈ xs, r.length = t.fields.length) → (∀ r ∈ ys, r.length = t.fields.length) →
      xs.map (projRow lv t.fields) = ys.map (projRow lv t.fields) →
      ∀ seen, validatePivot t n (t.names.filter fun x => x != n && x != v) cols xs seen =
        validatePivot t n (t.names.filter fun x => x != n && x != v) cols ys seen := by
    intro xs
    induction xs with
    | nil => intro ys _ _ heq seen; cases ys with | nil => rfl | cons _ _ => simp at heq
    | cons x xs ih =>
      intro ys hx hy heq seen
      cases ys with
      | nil => simp at heq
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at heq
        have hpn : project t.names [n] x = project t.names [n] y := by
          unfold project TableTy.names
          simp only [List.filterMap_cons,List.filterMap_nil,
            projRow_lookup lv (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1 hn hkn]
        have hpk : project t.names (t.names.filter fun z => z != n && z != v) x =
            project t.names (t.names.filter fun z => z != n && z != v) y :=
          projRow_project lv hkl hkk (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1
        unfold validatePivot
        rw [hpn,hpk]
        cases project t.names [n] y with
        | nil => rfl
        | cons u us =>
          cases us with
          | cons _ _ => simp only
          | nil =>
            cases u with | mk _ vp =>
            cases vp with
            | text c =>
              dsimp only
              split
              · rfl
              · exact ih ys (fun r hr => hx r (List.mem_cons_of_mem _ hr))
                  (fun r hr => hy r (List.mem_cons_of_mem _ hr)) heq.2 _
            | _ => simp only
  exact aux a b (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) eq

theorem projTable_wider (lv : Level) {t out : TableTy} {n v : String} {nf vf : Field}
    {cols : List String} {kl : Label} {a b r₁ r₂ : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hn : t.lookup n = .ok nf) (hv : t.lookup v = .ok vf)
    (hkl : t.labels ((t.fields.filter fun f => f.name != n && f.name != v).map Field.name) = .ok kl)
    (hm : out.membership = (t.axes.join kl).join nf.label)
    (ho : out.order = (t.axes.join kl).join nf.label)
    (hl : out.fields.length = ((t.fields.filter fun f : Field => f.name != n && f.name != v).map (fun f : Field => {f with label := f.label.join ((t.axes.join kl).join nf.label)}) ++
      cols.map (fun c => Field.mk c ⟨vf.ty.base,true⟩ (vf.label.join ((t.axes.join kl).join nf.label)) vf.grain .raw)).length)
    (hlab : ∀ pair ∈ out.fields.zip ((t.fields.filter fun f : Field => f.name != n && f.name != v).map (fun f : Field => {f with label := f.label.join ((t.axes.join kl).join nf.label)}) ++
      cols.map (fun c => Field.mk c ⟨vf.ty.base,true⟩ (vf.label.join ((t.axes.join kl).join nf.label)) vf.grain .raw)),
      lv.keep pair.1.label = lv.keep pair.2.label)
    (prev : projTable lv t a b)
    (ev₁ : wider t n v cols a = .ok r₁) (ev₂ : wider t n v cols b = .ok r₂) :
    projTable lv out r₁ r₂ := by
  unfold projTable at prev ⊢
  rw [hm,ho]
  intro hd
  simp only [hd,↓reduceIte]
  have hd' := hd
  simp only [TableTy.axes,lv.keep_join_iff] at hd'
  obtain ⟨⟨⟨hma,hoa⟩,hkk⟩,hkn⟩ := hd'
  have prev := prev hma; simp only [hoa,↓reduceIte] at prev
  have hnf : t.fields.find? (·.name == n) = some nf := by
    unfold TableTy.lookup at hn; cases hf : t.fields.find? (·.name == n) <;> simp [hf] at hn; exact hn ▸ rfl
  have hvf : t.fields.find? (·.name == v) = some vf := by
    unfold TableTy.lookup at hv; cases hf : t.fields.find? (·.name == v) <;> simp [hf] at hv; exact hv ▸ rfl
  let kept := t.fields.filter fun f => f.name != n && f.name != v
  have hkn_eq : kept.map Field.name = t.names.filter (fun x => x != n && x != v) := by
    simp only [kept,TableTy.names,List.filter_map]; rfl
  have hkl' : t.labels (t.names.filter fun x => x != n && x != v) = .ok kl := hkn_eq ▸ hkl
  unfold wider at ev₁ ev₂
  simp only [hv,Bind.bind,Except.bind,Pure.pure,Except.pure] at ev₁ ev₂
  cases hp₁ : validatePivot t n (t.names.filter fun x => x != n && x != v) cols a [] <;> simp only [hp₁] at ev₁ <;> try cases ev₁
  cases hp₂ : validatePivot t n (t.names.filter fun x => x != n && x != v) cols b [] <;> simp only [hp₂] at ev₂ <;> try cases ev₂
  have hkeys : firstPer id (a.map (project t.names (t.names.filter fun x => x != n && x != v))) =
      firstPer id (b.map (project t.names (t.names.filter fun x => x != n && x != v))) := by
    have hmap : a.map (project t.names (t.names.filter fun x => x != n && x != v)) =
        b.map (project t.names (t.names.filter fun x => x != n && x != v)) := by
      have aux : ∀ xs ys : Rows, (∀ r ∈ xs, r.length = t.fields.length) → (∀ r ∈ ys, r.length = t.fields.length) →
          xs.map (projRow lv t.fields) = ys.map (projRow lv t.fields) →
          xs.map (project t.names (t.names.filter fun x => x != n && x != v)) =
          ys.map (project t.names (t.names.filter fun x => x != n && x != v)) := by
        intro xs
        induction xs with
        | nil => intro ys _ _ heq; cases ys <;> simp at heq ⊢
        | cons x xs ih =>
          intro ys hx hy heq
          cases ys with
          | nil => simp at heq
          | cons y ys =>
            simp only [List.map_cons,List.cons.injEq] at heq ⊢
            exact ⟨projRow_project lv hkl' hkk (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1,
              ih ys (fun r hr => hx r (List.mem_cons_of_mem _ hr)) (fun r hr => hy r (List.mem_cons_of_mem _ hr)) heq.2⟩
      exact aux a b (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) prev
    rw [hmap]
  rw [hkeys]
  simp only [List.map_map]
  apply List.map_congr_left
  intro key hkey
  have hkey_mem : key ∈ b.map (project t.names (t.names.filter fun x => x != n && x != v)) := by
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
    exact sub _ key hkey
  obtain ⟨rb,hrb,rfl⟩ := List.mem_map.mp hkey_mem
  have hkey_len : (project t.names (t.names.filter fun x => x != n && x != v) rb).length =
      (kept.map fun f => {f with label := f.label.join ((t.axes.join kl).join nf.label)}).length := by
    rw [List.length_map,← hkn_eq]
    have aux : ∀ fs : List Field, (∀ f ∈ fs, t.fields.find? (·.name == f.name) = some f) →
        (project t.names (fs.map Field.name) rb).length = fs.length := by
      intro fs hfs
      induction fs with
      | nil => simp [project]
      | cons f rest ih =>
        have hf' := hfs f List.mem_cons_self
        have hex : f.name ∈ t.names := List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some hf',rfl⟩
        obtain ⟨w,hw⟩ := lookup_some_of_mem (ht₂.2 rb hrb).1 hex
        simp only [project,TableTy.names,List.map_cons,List.filterMap_cons,hw,List.length_cons,Nat.succ.injEq]
        exact ih (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    exact aux kept fun f hm => lookup_find_nodup ht₂.1 (List.mem_filter.mp hm).1
  dsimp only [Function.comp_def]
  rw [projRow_congr_labels lv hl hlab,projRow_congr_labels lv hl hlab]
  rw [projRow_append lv hkey_len,projRow_append lv hkey_len]
  congr 1
  cases hkv : lv.keep vf.label with
  | false =>
    have hnone : ∀ f ∈ cols.map (fun c => Field.mk c ⟨vf.ty.base,true⟩ (vf.label.join ((t.axes.join kl).join nf.label)) vf.grain .raw),
        lv.keep f.label = false := by
      intro f hf; obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf; simp [lv.keep_join,hkv]
    rw [projRow_empty_all lv hnone,projRow_empty_all lv hnone]
  | true =>
    have hsp : ∀ c, spreadCell t (t.names.filter fun x => x != n && x != v) n v a ⟨vf.ty.base,true⟩ (project t.names (t.names.filter fun x => x != n && x != v) rb) c =
        spreadCell t (t.names.filter fun x => x != n && x != v) n v b ⟨vf.ty.base,true⟩ (project t.names (t.names.filter fun x => x != n && x != v) rb) c := by
      intro c
      unfold spreadCell
      have hfind : ∀ xs ys : Rows, (∀ r ∈ xs, r.length = t.fields.length) → (∀ r ∈ ys, r.length = t.fields.length) →
          xs.map (projRow lv t.fields) = ys.map (projRow lv t.fields) →
          ((xs.find? fun r => project t.names (t.names.filter fun x => x != n && x != v) r == project t.names (t.names.filter fun x => x != n && x != v) rb &&
            (project t.names [n] r).map Value.payload == [.text c]).bind fun r => (project t.names [v] r).head?) =
          ((ys.find? fun r => project t.names (t.names.filter fun x => x != n && x != v) r == project t.names (t.names.filter fun x => x != n && x != v) rb &&
            (project t.names [n] r).map Value.payload == [.text c]).bind fun r => (project t.names [v] r).head?) := by
        intro xs
        induction xs with
        | nil => intro ys _ _ heq; cases ys <;> simp at heq ⊢
        | cons x xs ih =>
          intro ys hx hy heq
          cases ys with
          | nil => simp at heq
          | cons y ys =>
            simp only [List.map_cons,List.cons.injEq] at heq
            have hpk := projRow_project lv hkl' hkk (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1
            have hpn : project t.names [n] x = project t.names [n] y := by
              unfold project TableTy.names
              simp only [List.filterMap_cons,List.filterMap_nil,
                projRow_lookup lv (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1 hnf hkn]
            have hpv : project t.names [v] x = project t.names [v] y := by
              unfold project TableTy.names
              simp only [List.filterMap_cons,List.filterMap_nil,
                projRow_lookup lv (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1 hvf hkv]
            simp only [List.find?_cons,hpk,hpn]
            cases (project t.names (t.names.filter fun z => z != n && z != v) y == project t.names (t.names.filter fun z => z != n && z != v) rb &&
                (project t.names [n] y).map Value.payload == [.text c]) with
            | true => simp [hpv]
            | false =>
              exact ih ys (fun r hr => hx r (List.mem_cons_of_mem _ hr))
                (fun r hr => hy r (List.mem_cons_of_mem _ hr)) heq.2
      dsimp only
      rw [hfind a b (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) prev]
    congr 1; apply List.map_congr_left; intro c _; exact hsp c

theorem whereRows_eq_filter {names : List String} {e : Expr} {xs out : Rows}
    (ok : whereRows names e xs = .ok out) :
    (∀ r ∈ xs, ∃ v, evalExpr (names.zip r) e = .ok v) ∧
    out = xs.filter (fun r => match evalExpr (names.zip r) e with | .ok v => v.payload == .bool true | .error _ => false) := by
  induction xs generalizing out with
  | nil =>
    unfold whereRows at ok; cases ok; exact ⟨by simp,rfl⟩
  | cons r rs ih =>
    unfold whereRows at ok
    cases he : evalExpr (names.zip r) e with
    | error _ => rw [he] at ok; cases ok
    | ok v =>
      rw [he] at ok
      cases hr : whereRows names e rs with
      | error _ => rw [hr] at ok; cases ok
      | ok rest =>
        rw [hr] at ok; cases ok
        obtain ⟨ih1,ih2⟩ := ih hr
        refine ⟨?_,?_⟩
        · intro x hx; rcases List.mem_cons.mp hx with rfl|ht
          · exact ⟨v,he⟩
          · exact ih1 x ht
        · simp only [List.filter_cons,he,ih2]

theorem projTable_where_ordered (lv : Level) {t out : TableTy} {e : Expr} {a b r₁ r₂ : Rows}
    (hf : out.fields = t.fields)
    (prev : a.map (projRow lv t.fields) = b.map (projRow lv t.fields))
    (hag : ∀ k (hk₁ : k < a.length) (hk₂ : k < b.length) v₁ v₂,
      evalExpr (t.names.zip (a[k]'hk₁)) e = .ok v₁ →
      evalExpr (t.names.zip (b[k]'hk₂)) e = .ok v₂ → v₁ = v₂)
    (ev₁ : whereRows t.names e a = .ok r₁) (ev₂ : whereRows t.names e b = .ok r₂) :
    r₁.map (projRow lv out.fields) = r₂.map (projRow lv out.fields) := by
  rw [hf]
  induction a generalizing b r₁ r₂ with
  | nil =>
    cases b with
    | nil => unfold whereRows at ev₁ ev₂; cases ev₁; cases ev₂; rfl
    | cons _ _ => simp at prev
  | cons x xs ih =>
    cases b with
    | nil => simp at prev
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at prev
      unfold whereRows at ev₁ ev₂
      cases ex : evalExpr (t.names.zip x) e with
      | error _ => rw [ex] at ev₁; cases ev₁
      | ok vx =>
        cases ey : evalExpr (t.names.zip y) e with
        | error _ => rw [ey] at ev₂; cases ev₂
        | ok vy =>
          rw [ex] at ev₁; rw [ey] at ev₂
          cases hxs : whereRows t.names e xs with
          | error _ => rw [hxs] at ev₁; cases ev₁
          | ok rx =>
            cases hys : whereRows t.names e ys with
            | error _ => rw [hys] at ev₂; cases ev₂
            | ok ry =>
              rw [hxs] at ev₁; rw [hys] at ev₂; cases ev₁; cases ev₂
              have eqv := hag 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) vx vy ex ey
              subst eqv
              have ihr := ih prev.2 (fun k hk₁ hk₂ => hag (k + 1) (Nat.succ_lt_succ hk₁) (Nat.succ_lt_succ hk₂)) hxs hys
              cases vx.payload == .bool true <;> simp [prev.1,ihr]

theorem projTable_where_perm (lv : Level) {t out : TableTy} {e : Expr} {a b r₁ r₂ : Rows}
    (hf : out.fields = t.fields)
    (prev : (a.map (projRow lv t.fields)).Perm (b.map (projRow lv t.fields)))
    (hag : ∀ x ∈ a, ∀ y ∈ b, projRow lv t.fields x = projRow lv t.fields y →
      ∀ v₁ v₂, evalExpr (t.names.zip x) e = .ok v₁ → evalExpr (t.names.zip y) e = .ok v₂ → v₁ = v₂)
    (ev₁ : whereRows t.names e a = .ok r₁) (ev₂ : whereRows t.names e b = .ok r₂) :
    (r₁.map (projRow lv out.fields)).Perm (r₂.map (projRow lv out.fields)) := by
  rw [hf]
  obtain ⟨ha,rfl⟩ := whereRows_eq_filter ev₁
  obtain ⟨hb,rfl⟩ := whereRows_eq_filter ev₂
  apply filter_perm_of_agree (projRow lv t.fields) (projRow lv t.fields) _ _ prev
  intro x hx y hy eq
  obtain ⟨v₁,hv₁⟩ := ha x hx
  obtain ⟨v₂,hv₂⟩ := hb y hy
  rw [hv₁,hv₂,hag x hx y hy eq v₁ v₂ hv₁ hv₂]

theorem deriveRow_proj_eq (lv : Level) {t out : TableTy} {xs : List NamedExpr}
    {r₁ r₂ u₁ u₂ : List Value}
    (hl₁ : r₁.length = t.fields.length) (hl₂ : r₂.length = t.fields.length)
    (eq : projRow lv t.fields r₁ = projRow lv t.fields r₂)
    (hfields : ∀ f ∈ out.fields,
      match xs.lookup f.name with
      | none => t.fields.find? (·.name == f.name) = some f
      | some e =>
        (identityAssignment f.name e = true → ∃ old, t.fields.find? (·.name == f.name) = some old ∧ old.label = f.label) ∧
        (identityAssignment f.name e = false → f.label = e.label))
    (hag : ∀ n e, xs.lookup n = some e → lv.keep e.label = true →
      ∀ v₁ v₂, evalExpr (t.names.zip r₁) e = .ok v₁ → evalExpr (t.names.zip r₂) e = .ok v₂ → v₁ = v₂)
    (hu₁ : (xs.mapM fun pair : NamedExpr => (evalExpr (t.names.zip r₁) pair.2).map (pair.1, ·)).map
      (fun ups => out.names.filterMap fun n => (ups ++ t.names.zip r₁).lookup n) = .ok u₁)
    (hu₂ : (xs.mapM fun pair : NamedExpr => (evalExpr (t.names.zip r₂) pair.2).map (pair.1, ·)).map
      (fun ups => out.names.filterMap fun n => (ups ++ t.names.zip r₂).lookup n) = .ok u₂) :
    projRow lv out.fields u₁ = projRow lv out.fields u₂ := by
  cases hm₁ : xs.mapM (fun pair : NamedExpr => (evalExpr (t.names.zip r₁) pair.2).map (pair.1, ·)) with
  | error _ => rw [hm₁] at hu₁; cases hu₁
  | ok ups₁ =>
    cases hm₂ : xs.mapM (fun pair : NamedExpr => (evalExpr (t.names.zip r₂) pair.2).map (pair.1, ·)) with
    | error _ => rw [hm₂] at hu₂; cases hu₂
    | ok ups₂ =>
      rw [hm₁] at hu₁; rw [hm₂] at hu₂; cases hu₁; cases hu₂
      have hups : ∀ (ys : List NamedExpr) (r : List Value) (ups : List (String × Value)),
          ys.mapM (fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)) = .ok ups →
          ∀ n, match ys.lookup n with
            | none => ups.lookup n = none
            | some e => ∃ v, evalExpr (t.names.zip r) e = .ok v ∧ ups.lookup n = some v := by
        intro ys r
        induction ys with
        | nil => intro ups h n; cases h; rfl
        | cons hd tl ih =>
          cases hd with | mk hn he =>
          intro ups h n
          rw [List.mapM_cons] at h
          cases eh : evalExpr (t.names.zip r) he with
          | error _ => rw [eh] at h; simp only [Bind.bind,Except.bind,Except.map] at h; cases h
          | ok vh =>
            cases ht : tl.mapM (fun pair : NamedExpr => (evalExpr (t.names.zip r) pair.2).map (pair.1, ·)) with
            | error _ => rw [eh,ht] at h; simp only [Bind.bind,Except.bind,Except.map] at h; cases h
            | ok utl =>
              rw [eh,ht] at h; simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,Except.map,Except.ok.injEq] at h
              subst ups
              cases heq : (n == hn) with
              | true => simp only [List.lookup_cons,heq]; exact ⟨vh,eh,rfl⟩
              | false => simp only [List.lookup_cons,heq]; exact ih utl ht n
      have h1 := hups xs r₁ ups₁ hm₁
      have h2 := hups xs r₂ ups₂ hm₂
      have step : ∀ fs : List Field, (∀ f ∈ fs,
          match xs.lookup f.name with
          | none => t.fields.find? (·.name == f.name) = some f
          | some e =>
            (identityAssignment f.name e = true → ∃ old, t.fields.find? (·.name == f.name) = some old ∧ old.label = f.label) ∧
            (identityAssignment f.name e = false → f.label = e.label)) →
          projRow lv fs ((fs.map Field.name).filterMap fun n => (ups₁ ++ t.names.zip r₁).lookup n) =
          projRow lv fs ((fs.map Field.name).filterMap fun n => (ups₂ ++ t.names.zip r₂).lookup n) := by
        intro fs
        induction fs with
        | nil => intro _; rfl
        | cons f rest ih =>
          intro hfs
          have hf := hfs f List.mem_cons_self
          have iht := ih fun g hg => hfs g (List.mem_cons_of_mem _ hg)
          have hlk₁ := h1 f.name
          have hlk₂ := h2 f.name
          cases hlx : xs.lookup f.name with
          | none =>
            rw [hlx] at hf hlk₁ hlk₂
            have hmem : f.name ∈ t.names := List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some hf,rfl⟩
            obtain ⟨v₁,hv₁⟩ := lookup_some_of_mem hl₁ hmem
            obtain ⟨v₂,hv₂⟩ := lookup_some_of_mem hl₂ hmem
            have ha₁ : (ups₁ ++ t.names.zip r₁).lookup f.name = some v₁ := by
              rw [List.lookup_append,hlk₁]; exact hv₁
            have ha₂ : (ups₂ ++ t.names.zip r₂).lookup f.name = some v₂ := by
              rw [List.lookup_append,hlk₂]; exact hv₂
            simp only [List.map_cons,List.filterMap_cons,ha₁,ha₂,projRow,List.zip_cons_cons] at iht ⊢
            cases hk : lv.keep f.label with
            | false => simpa [hk,projRow] using iht
            | true =>
              have lk := projRow_lookup lv hl₁ hl₂ eq hf hk
              rw [hv₁,hv₂] at lk; cases lk
              simpa [hk,projRow] using iht
          | some e =>
            rw [hlx] at hf hlk₁ hlk₂
            obtain ⟨v₁,ev₁,hu1⟩ := hlk₁
            obtain ⟨v₂,ev₂,hu2⟩ := hlk₂
            have ha₁ : (ups₁ ++ t.names.zip r₁).lookup f.name = some v₁ := by rw [List.lookup_append,hu1]; rfl
            have ha₂ : (ups₂ ++ t.names.zip r₂).lookup f.name = some v₂ := by rw [List.lookup_append,hu2]; rfl
            simp only [List.map_cons,List.filterMap_cons,ha₁,ha₂,projRow,List.zip_cons_cons] at iht ⊢
            cases hk : lv.keep f.label with
            | false => simpa [hk,projRow] using iht
            | true =>
              have eqv : v₁ = v₂ := by
                cases hid : identityAssignment f.name e with
                | false =>
                  have fl := hf.2 hid
                  exact hag f.name e hlx (fl ▸ hk) v₁ v₂ ev₁ ev₂
                | true =>
                  obtain ⟨old,hold,hlab⟩ := hf.1 hid
                  cases e with | e ety el ef eg term =>
                  cases term <;> simp [identityAssignment] at hid
                  subst hid
                  rw [evalExpr_field] at ev₁ ev₂
                  have lk := projRow_lookup lv hl₁ hl₂ eq hold (hlab ▸ hk)
                  unfold TableTy.names at ev₁ ev₂
                  rw [lk] at ev₁
                  cases hl' : ((t.fields.map Field.name).zip r₂).lookup f.name <;> simp [hl'] at ev₁ ev₂
                  exact ev₁.symm.trans ev₂
              subst eqv
              simpa [hk,projRow] using iht
      exact step out.fields hfields

end DanaCore

