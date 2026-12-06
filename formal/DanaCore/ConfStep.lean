import DanaCore.PlanNIAgg
import DanaCore.ExprNI
import DanaCore.LowInputs
import DanaCore.Releases
import DanaCore.Shuffle

namespace DanaCore

theorem projRow_confLevel (L : TagSet) (t : TableTy) (r : List Value) :
    projRow (confLevel L) t.fields r = visibleRow L t r := rfl

theorem projTable_confLevel (L : TagSet) (t : TableTy) (a b : Rows) :
    projTable (confLevel L) t a b ↔ lowTable L t a b := Iff.rfl

theorem lowValues_eq_visibleRow (L : TagSet) (fs : List Field) (vs : List Value)
    (hlen : vs.length = fs.length) :
    lowValues L fs vs = projRow (confLevel L) fs vs := by
  induction fs generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => simp at hlen
  | cons f fs ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      simp only [lowValues,projRow,List.zip_cons_cons,List.filterMap_cons,confLevel]
      by_cases hf : f.label.within L = true <;> simp [hf,ih vs hlen,projRow,confLevel]

theorem visibleRow_full (L : TagSet) {fs : List Field} {r : List Value}
    (hlen : r.length = fs.length) (hall : ∀ f ∈ fs, f.label.within L = true) :
    projRow (confLevel L) fs r = r := by
  rw [← lowValues_eq_visibleRow L fs r hlen]
  exact full_values L fs r hall

theorem lowTable_all_eq {L : TagSet} {t : TableTy} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hall : t.all.within L = true) (hlow : lowTable L t a b) : a = b := by
  obtain ⟨hm,ho,hfs⟩ := table_visible t L hall
  have heq := hlow hm
  simp only [ho,↓reduceIte] at heq
  have ha : a.map (visibleRow L t) = a :=
    (List.map_congr_left fun r hr => visibleRow_full L (ht₁.2 r hr).1 hfs).trans (List.map_id a)
  have hb : b.map (visibleRow L t) = b :=
    (List.map_congr_left fun r hr => visibleRow_full L (ht₂.2 r hr).1 hfs).trans (List.map_id b)
  rw [ha,hb] at heq
  exact heq

theorem checkSource_facts {p i s ctx} (hchk : checkSource p i s ctx = .ok ()) :
    s.ty.accepted.fields = declaredFields p i s ∧
    s.ty.quarantine = declaredQuarantine p i s ∧
    (s.columns.map Column.name).Nodup ∧
    ((∀ d n, s.ty.adapter = .db d n →
      ∃ kl, s.ty.accepted.labels (s.keys.headD s.ty.accepted.names) = .ok kl ∧
        s.ty.accepted.order.join kl = s.ty.accepted.order)) ∧
    ((∀ d n, s.ty.adapter ≠ .db d n) →
      ∀ col ∈ s.columns, col.label.join s.ty.accepted.membership = s.ty.accepted.membership ∧
        col.label.join s.ty.accepted.order = s.ty.accepted.order) := by
  unfold checkSource at hchk
  split at hchk
  · cases hchk
  rename_i hsc
  simp only [Bool.or_eq_true,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at hsc
  obtain ⟨⟨hfs,hq⟩,_⟩ := hsc
  obtain ⟨_,h1,hchk⟩ := ok_bind hchk
  simp only [require,Bool.and_eq_true,decide_eq_true_eq] at h1
  split at h1 <;> try cases h1
  rename_i hreq1
  have hnodup : (s.columns.map Column.name).Nodup := hreq1.1.2
  obtain ⟨_,h2,hchk⟩ := ok_bind hchk
  have hfor_col : ∀ cs : List Column,
      (forIn cs () (fun col _ => do
        require (identifier col.name && (false || (col.label.join s.ty.accepted.membership == s.ty.accepted.membership &&
          col.label.join s.ty.accepted.order == s.ty.accepted.order)) && col.risk != .fannedOut && (!col.person || !col.ty.nullable))
        if let some e := col.predicate then require (validExpr s.ty.accepted.fields e && e.ty == ⟨.bool,false⟩)
        pure (ForInStep.yield ())) = Except.ok ()) →
      ∀ c ∈ cs, c.label.join s.ty.accepted.membership = s.ty.accepted.membership ∧
        c.label.join s.ty.accepted.order = s.ty.accepted.order := by
    intro cs
    induction cs with
    | nil => intro _ _ hc; cases hc
    | cons hd tl ih =>
      intro hloop c hc
      simp only [List.forIn_cons] at hloop
      obtain ⟨w,hstep,hloop⟩ := ok_bind hloop
      obtain ⟨_,hreq,hstep⟩ := ok_bind hstep
      simp only [require,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hreq
      split at hreq <;> try cases hreq
      rename_i hcond
      have hw : w = ForInStep.yield () := by
        cases hp : hd.predicate with
        | none => rw [hp] at hstep; exact (Except.ok.inj hstep).symm
        | some e =>
          rw [hp] at hstep
          obtain ⟨_,hpred,hstep⟩ := ok_bind hstep
          exact (Except.ok.inj hstep).symm
      subst hw
      dsimp only at hloop
      rcases List.mem_cons.mp hc with rfl|htl
      · exact hcond.1.1.2
      · exact ih hloop c htl
  cases had : s.ty.adapter with
  | db d n =>
    simp only [had] at hchk
    obtain ⟨_,hkeys,hchk⟩ := ok_bind hchk
    obtain ⟨kl,hkl,hchk⟩ := ok_bind hchk
    obtain ⟨_,hord,_⟩ := ok_bind hchk
    simp only [require,beq_iff_eq] at hord
    split at hord <;> try cases hord
    rename_i hjo
    exact ⟨hfs,hq,hnodup,fun _ _ _ => ⟨kl,hkl,hjo⟩,fun hndb => absurd rfl (hndb d n)⟩
  | file path =>
    simp only [had] at hchk
    obtain ⟨_,hkeys,hchk⟩ := ok_bind hchk
    obtain ⟨_,hcols,_⟩ := ok_bind hchk
    exact ⟨hfs,hq,hnodup,(fun _ _ h => nomatch h),fun _ => hfor_col s.columns hcols⟩
  | https host path cred mode keys =>
    simp only [had] at hchk
    obtain ⟨_,hurl,hchk⟩ := ok_bind hchk
    obtain ⟨_,hkeys,hchk⟩ := ok_bind hchk
    obtain ⟨_,hcols,_⟩ := ok_bind hchk
    exact ⟨hfs,hq,hnodup,(fun _ _ h => nomatch h),fun _ => hfor_col s.columns hcols⟩

private theorem collectRows_db_unwrap {s : Source} {i : Nat} {good bad : Rows}
    {rs : List Record} {res : Rows × Rows}
    (hok : collectRows s true i good bad rs = .ok res) :
    ∃ raw : Rows,
      rs = raw.map Record.row ∧
      (∀ r ∈ raw, r.length = s.columns.length) ∧
      res.1 = orderedRows s true (raw.reverse ++ good) := by
  induction rs generalizing i good bad with
  | nil =>
    unfold collectRows at hok
    injection hok with heq
    subst heq
    exact ⟨[],rfl,by simp,by simp⟩
  | cons r rs ih =>
    rw [collectRows] at hok
    split at hok
    · cases hok
    rename_i xs ys hstep
    unfold insertRow at hstep
    cases hc : classify s r with
    | error e => rw [hc] at hstep; cases hstep
    | ok v =>
      rw [hc] at hstep
      cases v with
      | inl rej => cases hstep
      | inr vs =>
        dsimp only at hstep
        split at hstep
        · cases hstep
        cases hstep
        obtain ⟨raw,hmap,hlen,hord⟩ := ih hok
        have hr_eq : r = Record.row vs := by
          cases r with
          | invalid n k =>
            simp only [classify] at hc
            split at hc
            · cases hc
            · split at hc
              · cases hc
              · split at hc <;> cases hc
          | row ws =>
            simp only [classify] at hc
            split at hc
            · cases hc
            · split at hc
              · cases hc
              · cases hcf : constraintFailure (s.ty.accepted.names.zip ws) s.columns with
                | error e => rw [hcf] at hc; cases hc
                | ok opt =>
                  rw [hcf] at hc
                  cases opt with
                  | some _ => cases hc
                  | none => injection hc with h2; injection h2 with h3; rw [h3]
        have hvlen : vs.length = s.columns.length := (classified_row s r vs hc).1
        refine ⟨vs::raw,by simp [hr_eq,hmap],?_,?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|htl
          · exact hvlen
          · exact hlen x htl
        · simpa [List.reverse_cons,List.append_assoc] using hord

private def classifyGood (s : Source) (r : Record) : Option (List Value) :=
  match classify s r with | .ok (.inr vs) => some vs | _ => none

private def classifyBad (s : Source) (r : Record) : Bool :=
  match classify s r with | .ok (.inl _) => true | _ => false

private theorem collectRows_nondb_partition {s : Source} {db : Bool} {i : Nat} {good bad : Rows}
    {rs : List Record} {res : Rows × Rows}
    (hdb : db = false)
    (hok : collectRows s db i good bad rs = .ok res) :
    res.1.Perm (good ++ rs.filterMap (classifyGood s)) ∧
    res.2.length = bad.length + (rs.filter (classifyBad s)).length := by
  induction rs generalizing i good bad with
  | nil =>
    unfold collectRows at hok
    injection hok with heq
    subst heq
    simp [orderedRows,hdb,List.reverse_perm]
  | cons r rs ih =>
    rw [collectRows] at hok
    split at hok
    · cases hok
    rename_i xs ys hstep
    unfold insertRow at hstep
    split at hstep
    · cases hstep
    · rename_i n k hc
      split at hstep
      · cases hstep
      split at hstep
      · cases hstep
      cases hstep
      obtain ⟨hg,hb⟩ := ih hok
      constructor
      · rw [List.filterMap_cons,classifyGood,hc]; exact hg
      · rw [List.filter_cons,classifyBad,hc]
        simp only [↓reduceIte,List.length_cons] at hb ⊢; omega
    · rename_i vs hc
      split at hstep
      · cases hstep
      cases hstep
      obtain ⟨hg,hb⟩ := ih hok
      constructor
      · rw [List.filterMap_cons,classifyGood,hc]; dsimp only
        exact hg.trans List.perm_middle.symm
      · rw [List.filter_cons,classifyBad,hc]; exact hb

private theorem list_filterMap_perm_of_map_perm {α β γ : Type}
    {f : α → β} {g : β → Option γ} {xs ys : List α}
    (hp : (xs.map f).Perm (ys.map f)) :
    (xs.filterMap (fun x => g (f x))).Perm (ys.filterMap (fun y => g (f y))) := by
  have h1 : xs.filterMap (fun x => g (f x)) = (xs.map f).filterMap g := by
    rw [List.filterMap_map]; rfl
  have h2 : ys.filterMap (fun y => g (f y)) = (ys.map f).filterMap g := by
    rw [List.filterMap_map]; rfl
  rw [h1,h2]
  exact hp.filterMap g

theorem admitRows_low {L : TagSet} {p : Program} {i : Nat} {s : Source} {ctx : Option Context}
    {a b : Input} {g₁ b₁ g₂ b₂ : Rows}
    (hchk : checkSource p i s ctx = .ok ())
    (hlow : lowSource L s.ty.accepted a b)
    (ha : admitRows s (inputRecords a) = .ok (g₁,b₁))
    (hb : admitRows s (inputRecords b) = .ok (g₂,b₂)) :
    lowTable L s.ty.accepted g₁ g₂ ∧
    (∀ badTy, s.ty.quarantine = some badTy → lowTable L badTy b₁ b₂) := by
  obtain ⟨hfs,hq,hnodup,hdb_ord,hndb_col⟩ := checkSource_facts hchk
  have hfnodup : s.ty.accepted.names.Nodup := by
    unfold TableTy.names
    rw [hfs,declaredFields,List.map_map]
    exact hnodup
  have hf_len : s.ty.accepted.fields.length = s.columns.length := by
    rw [hfs,declaredFields,List.length_map]
  have hnon_db : (∀ d n, s.ty.adapter ≠ .db d n) →
      collectRows s false 1 [] [] (inputRecords a) = .ok (g₁,b₁) →
      collectRows s false 1 [] [] (inputRecords b) = .ok (g₂,b₂) →
      (∀ badTy, s.ty.quarantine = some badTy →
        badTy.membership = s.ty.accepted.membership ∧ badTy.order = s.ty.accepted.order ∧
        ∀ f ∈ badTy.fields, f.label = s.ty.accepted.all) →
      lowTable L s.ty.accepted g₁ g₂ ∧
      (∀ badTy, s.ty.quarantine = some badTy → lowTable L badTy b₁ b₂) := by
    intro hndb ha' hb' hbad_shape
    have hcols_vis : s.ty.accepted.membership.within L = true →
        ∀ f ∈ s.ty.accepted.fields, f.label.within L = true := by
      intro hm f hf
      rw [hfs,declaredFields] at hf
      obtain ⟨col,hcol,rfl⟩ := List.mem_map.mp hf
      have hjoin := (hndb_col hndb col hcol).1
      rw [← hjoin] at hm
      exact ((within_join _ _ _).mp hm).1
    cases ho : s.ty.accepted.order.within L with
    | true =>
      have hall_of : s.ty.accepted.membership.within L = true → s.ty.accepted.all.within L = true := by
        intro hm
        unfold TableTy.all
        rw [← List.foldl_map (f := Field.label) (g := Label.join)]
        have hax : s.ty.accepted.axes.within L = true := (within_join _ _ _).mpr ⟨hm,ho⟩
        have aux : ∀ (ls : List Label) (acc : Label), acc.within L = true →
            (∀ l ∈ ls, l.within L = true) → (ls.foldl Label.join acc).within L = true := by
          intro ls
          induction ls with
          | nil => intro acc hacc _; exact hacc
          | cons l ls ih =>
            intro acc hacc hls
            exact ih _ ((within_join _ _ _).mpr ⟨hacc,hls l List.mem_cons_self⟩)
              (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        exact aux _ _ hax (fun l hl => by obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hl; exact hcols_vis hm f hf)
      constructor
      · intro hm
        have hrec := full_records (hall_of hm) hlow
        rw [hrec] at ha; rw [ha] at hb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj hb)
        simp [ho]
      · intro badTy hbad hm
        rw [(hbad_shape badTy hbad).1] at hm
        have hrec := full_records (hall_of hm) hlow
        rw [hrec] at ha; rw [ha] at hb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj hb)
        split <;> simp
    | false =>
      have hall_f : s.ty.accepted.all.within L = false := by
        cases h : s.ty.accepted.all.within L with
        | false => rfl
        | true => exact absurd (table_visible _ _ h).2.1 (by simp [ho])
      have hlow_row : ∀ hm : s.ty.accepted.membership.within L = true,
          ∀ r : Record, lowRecord L s.ty.accepted r =
            match r with | .row vs => .row vs | .invalid _ _ => .invalid "" "" := by
        intro hm r
        cases r with
        | row vs => simp [lowRecord,full_values L s.ty.accepted.fields vs (hcols_vis hm)]
        | invalid n k => simp [lowRecord,hall_f]
      obtain ⟨hg₁,hb₁⟩ := collectRows_nondb_partition rfl ha'
      obtain ⟨hg₂,hb₂⟩ := collectRows_nondb_partition rfl hb'
      simp only [List.nil_append,List.length_nil,Nat.zero_add] at hg₁ hb₁ hg₂ hb₂
      constructor
      · intro hm
        simp only [ho,Bool.false_eq_true,↓reduceIte]
        have hlow' := hlow hm
        simp only [ho,Bool.false_eq_true,↓reduceIte] at hlow'
        let pick : Record → Option (List Value) := fun r => match r with
          | .row vs => match classify s (.row vs) with | .ok (.inr ws) => some ws | _ => none
          | .invalid _ _ => none
        have hpick : ∀ r : Record, pick (lowRecord L s.ty.accepted r) = classifyGood s r := by
          intro r
          rw [hlow_row hm r]
          cases r with
          | row vs => rfl
          | invalid n k =>
            have hne : ∀ vs, classify s (.invalid n k) ≠ .ok (.inr vs) := by
              intro vs h
              simp only [classify] at h
              split at h
              · cases h
              · split at h
                · cases h
                · split at h <;> cases h
            unfold classifyGood
            cases hc : classify s (.invalid n k) with
            | error _ => rfl
            | ok v =>
              cases v with
              | inl _ => rfl
              | inr vs => exact absurd hc (hne vs)
        have hp_good : ((inputRecords a).filterMap (classifyGood s)).Perm
            ((inputRecords b).filterMap (classifyGood s)) := by
          have := list_filterMap_perm_of_map_perm (g := pick) hlow'
          simpa [hpick] using this
        exact ((hg₁.trans (hp_good.trans hg₂.symm)).map _)
      · intro badTy hbad hm
        have hbd := hbad_shape badTy hbad
        rw [hbd.1] at hm
        simp only [hbd.2.1,ho,Bool.false_eq_true,↓reduceIte]
        have hlow' := hlow hm
        simp only [ho,Bool.false_eq_true,↓reduceIte] at hlow'
        let isBad : Record → Option Unit := fun r => match r with
          | .invalid _ _ => some ()
          | .row vs => match classify s (.row vs) with | .ok (.inl _) => some () | _ => none
        have hbad_rec : ∀ rs : List Record,
            (∀ r ∈ rs, match classify s r with | .error _ => False | .ok _ => True) →
            (rs.filter (classifyBad s)).length =
            (rs.filterMap (fun r => isBad (lowRecord L s.ty.accepted r))).length := by
          intro rs hok_r
          induction rs with
          | nil => rfl
          | cons r rs ih =>
            have hr := hok_r r List.mem_cons_self
            have htl := ih (fun x hx => hok_r x (List.mem_cons_of_mem _ hx))
            rw [List.filter_cons,List.filterMap_cons,hlow_row hm r]
            cases r with
            | invalid n k =>
              cases hc : classify s (.invalid n k) with
              | error _ => rw [hc] at hr; cases hr
              | ok v =>
                cases v with
                | inl _ => simp [isBad,classifyBad,hc,htl]
                | inr _ =>
                  simp only [classify] at hc
                  split at hc
                  · cases hc
                  · split at hc
                    · cases hc
                    · split at hc <;> cases hc
            | row vs =>
              cases hc : classify s (.row vs) with
              | error _ => rw [hc] at hr; cases hr
              | ok v =>
                cases v with
                | inl _ => simp [isBad,classifyBad,hc,htl]
                | inr _ => simp [isBad,classifyBad,hc,htl]
        have hno_err : ∀ {k g d rs res}, collectRows s false k g d rs = .ok res →
            ∀ r ∈ rs, match classify s r with | .error _ => False | .ok _ => True := by
          intro k g d rs res hcr
          induction rs generalizing k g d with
          | nil => intro _ hc; cases hc
          | cons r rs ih =>
            rw [collectRows] at hcr
            split at hcr
            · cases hcr
            rename_i xs ys hstep
            intro x hx
            rcases List.mem_cons.mp hx with rfl|htl
            · unfold insertRow at hstep
              cases hc : classify s x with
              | error _ => rw [hc] at hstep; cases hstep
              | ok _ => simp
            · exact ih hcr x htl
        have hblen : b₁.length = b₂.length := by
          rw [hb₁,hb₂,hbad_rec _ (hno_err ha'),hbad_rec _ (hno_err hb')]
          exact (list_filterMap_perm_of_map_perm (g := isBad) hlow').length_eq
        have hvis_nil : ∀ r : List Value, visibleRow L badTy r = [] := by
          intro r
          unfold visibleRow
          apply List.filterMap_eq_nil_iff.mpr
          intro pair hp
          rcases pair with ⟨f,v⟩
          have hf : f ∈ badTy.fields := (List.of_mem_zip hp).1
          simp only [hbd.2.2 f hf,hall_f,Bool.false_eq_true,↓reduceIte]
        have hmap_nil : ∀ xs : Rows, xs.map (visibleRow L badTy) = List.replicate xs.length [] := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ih => simp [hvis_nil,ih,List.replicate_succ]
        rw [hmap_nil b₁,hmap_nil b₂,hblen]
  cases had : s.ty.adapter with
  | db d n =>
    have hqnone : s.ty.quarantine = none := by rw [hq,declaredQuarantine,had]
    refine ⟨?_,fun _ ht => by rw [hqnone] at ht; cases ht⟩
    intro hm
    have ha' : collectRows s true 1 [] [] (inputRecords a) = .ok (g₁,b₁) := by
      unfold admitRows at ha; rw [had] at ha; exact ha
    have hb' : collectRows s true 1 [] [] (inputRecords b) = .ok (g₂,b₂) := by
      unfold admitRows at hb; rw [had] at hb; exact hb
    obtain ⟨raw₁,hr₁,hl₁,hg₁⟩ := collectRows_db_unwrap ha'
    obtain ⟨raw₂,hr₂,hl₂,hg₂⟩ := collectRows_db_unwrap hb'
    dsimp only at hg₁ hg₂
    have hlow' := hlow hm
    rw [hr₁,hr₂,List.map_map,List.map_map] at hlow'
    have hmap_eq : ∀ raw : Rows, (∀ r ∈ raw, r.length = s.columns.length) →
        raw.map (lowRecord L s.ty.accepted ∘ Record.row) =
        (raw.map (visibleRow L s.ty.accepted)).map Record.row := by
      intro raw hlen
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      simp only [Function.comp_apply,lowRecord,← projRow_confLevel]
      exact congrArg Record.row (lowValues_eq_visibleRow L s.ty.accepted.fields r (by rw [hf_len]; exact hlen r hr))
    rw [hmap_eq raw₁ hl₁,hmap_eq raw₂ hl₂] at hlow'
    have hraw_len : ∀ (raw : Rows), (∀ r ∈ raw, r.length = s.columns.length) →
        ∀ r ∈ raw, r.length = s.ty.accepted.fields.length := fun raw h r hr => by rw [hf_len]; exact h r hr
    cases ho : s.ty.accepted.order.within L with
    | false =>
      simp only [ho,Bool.false_eq_true,↓reduceIte] at hlow' ⊢
      have hp_vis : (raw₁.map (visibleRow L s.ty.accepted)).Perm (raw₂.map (visibleRow L s.ty.accepted)) := by
        have h := hlow'.filterMap (fun | Record.row vs => some vs | _ => none)
        simpa [List.filterMap_map,Function.comp_def] using h
      have hp₁ : g₁.Perm raw₁ := by
        rw [hg₁,List.append_nil,orderedRows]
        simp only [↓reduceIte]
        exact (List.mergeSort_perm _ _).trans (by rw [List.reverse_reverse])
      have hp₂ : g₂.Perm raw₂ := by
        rw [hg₂,List.append_nil,orderedRows]
        simp only [↓reduceIte]
        exact (List.mergeSort_perm _ _).trans (by rw [List.reverse_reverse])
      exact (hp₁.map _).trans (hp_vis.trans (hp₂.map _).symm)
    | true =>
      simp only [ho,↓reduceIte] at hlow' ⊢
      have heq_vis : raw₁.map (visibleRow L s.ty.accepted) = raw₂.map (visibleRow L s.ty.accepted) := by
        have h := congrArg (List.filterMap (fun | Record.row vs => some vs | _ => none)) hlow'
        simpa [List.filterMap_map,Function.comp_def] using h
      obtain ⟨kl,hkl,hjo⟩ := hdb_ord d n had
      have hkl_vis : kl.within L = true := by
        have := ho; rw [← hjo] at this; exact ((within_join _ _ _).mp this).2
      rw [hg₁,hg₂,List.append_nil,List.append_nil,orderedRows,orderedRows,List.reverse_reverse,List.reverse_reverse]
      simp only [↓reduceIte]
      have hord_lab : s.ty.accepted.labels (((s.keys.headD s.ty.accepted.names).map Order.asc).map Order.name) = .ok kl := by
        simpa [Order.name,List.map_map,Function.comp_def] using hkl
      apply mergeSort_map_eq (visibleRow L s.ty.accepted) _ _ raw₁ raw₂ heq_vis
      intro u hu v hv u' hu' v' hv' eu ev
      rw [projRow_rowOrder (confLevel L) hord_lab hkl_vis (hraw_len raw₁ hl₁ u hu) (hraw_len raw₂ hl₂ u' hu')
        (hraw_len raw₁ hl₁ v hv) (hraw_len raw₂ hl₂ v' hv') eu ev]
  | file path =>
    apply hnon_db (fun _ _ h => by rw [had] at h; cases h)
      (by unfold admitRows at ha; rw [had] at ha; exact ha)
      (by unfold admitRows at hb; rw [had] at hb; exact hb)
    intro badTy hbad
    rw [hq,declaredQuarantine,had] at hbad
    injection hbad with hbad; subst hbad
    exact ⟨rfl,rfl,fun f hf => by simp at hf; rcases hf with rfl|rfl|rfl <;> rfl⟩
  | https host path cred mode keys =>
    apply hnon_db (fun _ _ h => by rw [had] at h; cases h)
      (by unfold admitRows at ha; rw [had] at ha; exact ha)
      (by unfold admitRows at hb; rw [had] at hb; exact hb)
    intro badTy hbad
    rw [hq,declaredQuarantine,had] at hbad
    injection hbad with hbad; subst hbad
    exact ⟨rfl,rfl,fun f hf => by simp at hf; rcases hf with rfl|rfl|rfl <;> rfl⟩

theorem gather_low {L : TagSet} {p : Program} {ctx : Context} {ss : List Source} {idx : Nat}
    {xs ys : List Input} {sx sy : List SourceResult} {l₁ l₂ : Label}
    {ins₁ ins₂ : List (Rows × Rows)} {o₁ o₂ : Label}
    (hchk : ∀ k s, ss[k]? = some s → checkSource p (idx + k) s (some ctx) = .ok ())
    (hlow : lowInputs L ss xs ys)
    (hpx : prepareFrom ctx idx ss xs = some sx)
    (hpy : prepareFrom ctx idx ss ys = some sy)
    (hg₁ : gather ss sx l₁ = .ok (ins₁,o₁))
    (hg₂ : gather ss sy l₂ = .ok (ins₂,o₂)) :
    ∀ (k : Nat) (s : Source) (p₁ p₂ : Rows × Rows), ss[k]? = some s → ins₁[k]? = some p₁ → ins₂[k]? = some p₂ →
      lowTable L s.ty.accepted p₁.1 p₂.1 ∧
      (∀ badTy, s.ty.quarantine = some badTy → lowTable L badTy p₁.2 p₂.2) := by
  induction ss generalizing idx xs ys sx sy l₁ l₂ ins₁ ins₂ o₁ o₂ with
  | nil => intro k _ _ _ hs; simp at hs
  | cons s ss ih =>
    cases xs with
    | nil => simp [lowInputs] at hlow
    | cons x xs =>
      cases ys with
      | nil => simp [lowInputs] at hlow
      | cons y ys =>
        simp only [prepareFrom] at hpx hpy
        cases hu₁ : sourceRows ctx idx s x with
        | none => rw [hu₁] at hpx; cases hpx
        | some u₁ =>
          rw [hu₁] at hpx
          cases hv₁ : prepareFrom ctx (idx + 1) ss xs with
          | none => rw [hv₁] at hpx; cases hpx
          | some v₁ =>
            rw [hv₁] at hpx; injection hpx with hsx; subst hsx
            cases hu₂ : sourceRows ctx idx s y with
            | none => rw [hu₂] at hpy; cases hpy
            | some u₂ =>
              rw [hu₂] at hpy
              cases hv₂ : prepareFrom ctx (idx + 1) ss ys with
              | none => rw [hv₂] at hpy; cases hpy
              | some v₂ =>
                rw [hv₂] at hpy; injection hpy with hsy; subst hsy
                simp only [gather] at hg₁ hg₂
                cases hus₁ : u₁.2 with
                | error e => rw [hus₁] at hg₁; cases hg₁
                | ok pair₁ =>
                  rw [hus₁] at hg₁
                  cases hus₂ : u₂.2 with
                  | error e => rw [hus₂] at hg₂; cases hg₂
                  | ok pair₂ =>
                    rw [hus₂] at hg₂
                    dsimp only at hg₁ hg₂
                    cases hrest₁ : gather ss v₁ (l₁.join s.ty.accepted.outcome) with
                    | error _ => rw [hrest₁] at hg₁; cases hg₁
                    | ok r₁ =>
                      rw [hrest₁] at hg₁
                      cases hrest₂ : gather ss v₂ (l₂.join s.ty.accepted.outcome) with
                      | error _ => rw [hrest₂] at hg₂; cases hg₂
                      | ok r₂ =>
                        rw [hrest₂] at hg₂
                        injection hg₁ with hg₁; injection hg₁ with hi₁ ho₁; subst hi₁; subst ho₁
                        injection hg₂ with hg₂; injection hg₂ with hi₂ ho₂; subst hi₂; subst ho₂
                        intro k s' p₁ p₂ hs hp₁ hp₂
                        cases k with
                        | zero =>
                          simp only [List.getElem?_cons_zero,Option.some.injEq] at hs hp₁ hp₂
                          subst hs; subst hp₁; subst hp₂
                          have hadm : ∀ {z : Input} {u : SourceResult} {pair : Rows × Rows},
                              sourceRows ctx idx s z = some u → u.2 = .ok pair → admitRows s (inputRecords z) = .ok pair := by
                            intro z u pair hsr hu
                            unfold sourceRows at hsr
                            cases had : s.ty.adapter with
                            | db d n =>
                              cases z with
                              | rowsInput j rows =>
                                simp only [had] at hsr
                                split at hsr
                                · cases hsr
                                · injection hsr with hsr; subst hsr; exact hu
                              | pagesInput _ _ => simp [had] at hsr
                            | file path =>
                              cases z with
                              | rowsInput j rows =>
                                simp only [had] at hsr
                                split at hsr
                                · cases hsr
                                · injection hsr with hsr; subst hsr; exact hu
                              | pagesInput _ _ => simp [had] at hsr
                            | https h path cred mode ks =>
                              cases z with
                              | rowsInput _ _ => simp [had] at hsr
                              | pagesInput j pages =>
                                simp only [had] at hsr
                                split at hsr
                                · cases hsr
                                · cases hk : httpsKeys ctx (Adapter.https h path cred mode ks) s.ty.accepted.outcome with
                                  | error _ => rw [hk] at hsr; cases hsr
                                  | ok keys =>
                                    rw [hk] at hsr
                                    injection hsr with hsr; subst hsr; dsimp only at hu
                                    cases hpg : (paginate idx h path mode keys (pages.map Page.metadata)).2 with
                                    | error _ => rw [hpg] at hu; cases hu
                                    | ok _ => rw [hpg] at hu; exact hu
                          exact admitRows_low (hchk 0 s rfl) hlow.2.1 (hadm hu₁ hus₁) (hadm hu₂ hus₂)
                        | succ k =>
                          simp only [List.getElem?_cons_succ] at hs hp₁ hp₂
                          have hchk' : ∀ j s', ss[j]? = some s' → checkSource p (idx + 1 + j) s' (some ctx) = .ok () := by
                            intro j s' hj
                            rw [show idx + 1 + j = idx + (j + 1) by omega]
                            exact hchk (j + 1) s' hj
                          exact ih hchk' hlow.2.2 hv₁ hv₂ hrest₁ hrest₂ k s' p₁ p₂ hs hp₁ hp₂

theorem makeIntent_low {L : TagSet} {i : Nat} {s : Sink} {r₁ r₂ : Rows} {x₁ x₂ : Intent}
    (ht₁ : typedBag s.ty.input r₁) (ht₂ : typedBag s.ty.input r₂)
    (hlow : lowTable L s.ty.input r₁ r₂)
    (hm₁ : makeIntent i s r₁ = .ok x₁) (hm₂ : makeIntent i s r₂ = .ok x₂) :
    lowTable L s.ty.input x₁.rows x₂.rows := by
  unfold makeIntent at hm₁ hm₂
  cases hdest : s.ty.destination with
  | dbUpsert db tbl keys =>
    rw [hdest] at hm₁ hm₂
    dsimp only at hm₁ hm₂
    split at hm₁ <;> try cases hm₁
    split at hm₂ <;> try cases hm₂
    exact hlow
  | file path exp san =>
    rw [hdest] at hm₁ hm₂
    dsimp only at hm₁ hm₂
    cases san with
    | false => cases hm₁; cases hm₂; exact hlow
    | true =>
      cases hm₁; cases hm₂
      intro hm
      have hlow' := hlow hm
      let serVis : List Value → List Value := fun vs =>
        let fsVis := s.ty.input.fields.filter (fun f => f.label.within L)
        (fsVis.zip vs).map serializeCell
      have hser : ∀ r : List Value, r.length = s.ty.input.fields.length →
          visibleRow L s.ty.input ((s.ty.input.fields.zip r).map serializeCell) = serVis (visibleRow L s.ty.input r) := by
        intro r hlen
        dsimp only [serVis]
        have aux : ∀ (fs : List Field) (vs : List Value), vs.length = fs.length →
            ((fs.zip ((fs.zip vs).map serializeCell)).filterMap fun (f,v) => if f.label.within L then some v else none) =
            (((fs.filter (fun f => f.label.within L)).zip
              ((fs.zip vs).filterMap fun (f,v) => if f.label.within L then some v else none)).map serializeCell) := by
          intro fs
          induction fs with
          | nil => intro vs _; cases vs <;> simp
          | cons f fs ih =>
            intro vs hl
            cases vs with
            | nil => simp at hl
            | cons v vs =>
              simp only [List.length_cons,Nat.succ.injEq] at hl
              simp only [List.zip_cons_cons,List.map_cons,List.filterMap_cons,List.filter_cons]
              cases hf : f.label.within L with
              | false => simp [ih vs hl]
              | true => simp [ih vs hl]
        exact aux s.ty.input.fields r hlen
      have h1 : (r₁.map fun r => (s.ty.input.fields.zip r).map serializeCell).map (visibleRow L s.ty.input) =
          (r₁.map (visibleRow L s.ty.input)).map serVis := by
        rw [List.map_map,List.map_map]
        exact List.map_congr_left fun r hr => hser r (ht₁.2 r hr).1
      have h2 : (r₂.map fun r => (s.ty.input.fields.zip r).map serializeCell).map (visibleRow L s.ty.input) =
          (r₂.map (visibleRow L s.ty.input)).map serVis := by
        rw [List.map_map,List.map_map]
        exact List.map_congr_left fun r hr => hser r (ht₂.2 r hr).1
      rw [h1,h2]
      cases ho : s.ty.input.order.within L with
      | true => simp only [ho,↓reduceIte] at hlow' ⊢; rw [hlow']
      | false => simp only [ho,Bool.false_eq_true,↓reduceIte] at hlow' ⊢; exact hlow'.map serVis
  | stdout =>
    rw [hdest] at hm₁ hm₂; cases hm₁; cases hm₂; exact hlow

end DanaCore
