import DanaCore.ConfStep
import DanaCore.ExprNITrust
import DanaCore.PlanNI

namespace DanaCore

def trustedRecord (t : TableTy) : Record → Record
  | .row vs =>
    if vs.length == t.fields.length then .row (projRow trustLevel t.fields vs)
    else if t.membership.trust == .trusted then .row vs else .row []
  | .invalid n k => if t.membership.trust == .trusted then .invalid n k else .invalid "" ""

def trustedInput (s : Source) (a b : Input) : Prop :=
  s.ty.accepted.membership.trust = .trusted →
    (inputRecords a).map (trustedRecord s.ty.accepted) =
      (inputRecords b).map (trustedRecord s.ty.accepted) ∧
    match s.ty.adapter,a,b with
    | .https ..,.pagesInput _ pa,.pagesInput _ pb => pa.map Page.metadata = pb.map Page.metadata
    | _,_,_ => True

def trustedInputs : List Source → List Input → List Input → Prop
  | [],[],[] => True
  | s::ss,a::as,b::bs => trustedInput s a b ∧ trustedInputs ss as bs
  | _,_,_ => False

def dbRecordConform (s : Source) : Record → Prop
  | .invalid _ _ => True
  | .row vs =>
    vs.length = s.columns.length ∧
    ∀ pair ∈ s.columns.zip vs, pair.1.ty = pair.2.ty ∧ conforms pair.1.ty pair.2.payload

def dbInputConform (s : Source) (x : Input) : Prop :=
  match s.ty.adapter with
  | .db .. => ∀ r ∈ inputRecords x, dbRecordConform s r
  | _ => True

def dbInputsConform : List Source → List Input → Prop
  | [],[] => True
  | s::ss,x::xs => dbInputConform s x ∧ dbInputsConform ss xs
  | _,_ => False

def rowConstraintTrace (names : List String) (vs : List Value) : List Column → List (List (List Nat × Except Code String))
  | [] => []
  | c::cs =>
    match c.predicate with
    | none => rowConstraintTrace names vs cs
    | some e =>
      exprValidations [] (names.zip vs) e ::
        match evalExpr (names.zip vs) e with
        | .ok ⟨_,.bool true⟩ => rowConstraintTrace names vs cs
        | _ => []

def sourceConstraintTrace (s : Source) (x : Input) : List (List (List (List Nat × Except Code String))) :=
  match s.ty.adapter with
  | .db .. =>
    (inputRecords x).map fun
      | .row vs => rowConstraintTrace s.ty.accepted.names vs s.columns
      | .invalid _ _ => []
  | _ => []

def constraintTraces (ss : List Source) (xs : List Input) :
    List (List (List (List (List Nat × Except Code String)))) :=
  (ss.zip xs).map fun (s,x) => sourceConstraintTrace s x

theorem trustLevel_keep_iff (l : Label) : trustLevel.keep l = true ↔ l.trust = .trusted := by
  simp [trustLevel]

theorem trust_join_eq (a b : Label) :
    (a.join b).trust = .trusted ↔ a.trust = .trusted ∧ b.trust = .trusted := by
  simp [Label.join]

theorem projTable_refl (lv : Level) (t : TableTy) (a : Rows) : projTable lv t a a := by
  intro _
  split
  · rfl
  · exact List.Perm.refl _

theorem checkSource_trust_facts {p : Program} {i : Nat} {s : Source} {ctx : Option Context}
    (h : checkSource p i s ctx = .ok ()) :
    s.ty.accepted.fields = declaredFields p i s ∧
    s.ty.quarantine = declaredQuarantine p i s ∧
    (s.columns.map Column.name).Nodup ∧
    ((match s.ty.adapter with | .db .. => true | _ => false) = true →
      ∃ ol, s.ty.accepted.labels (s.keys.headD s.ty.accepted.names) = .ok ol ∧
        s.ty.accepted.order.join ol = s.ty.accepted.order) ∧
    (∀ col ∈ s.columns,
      ((match s.ty.adapter with | .db .. => true | _ => false) = false →
        col.label.join s.ty.accepted.membership = s.ty.accepted.membership ∧
        col.label.join s.ty.accepted.order = s.ty.accepted.order) ∧
      ∀ e, col.predicate = some e → validExpr s.ty.accepted.fields e = true ∧ e.ty = ⟨.bool,false⟩) := by
  unfold checkSource at h
  split at h
  · cases h
  rename_i hdecl
  simp only [Bool.or_eq_true,bne_iff_ne,not_or] at hdecl
  have hfs : s.ty.accepted.fields = declaredFields p i s := Classical.not_not.mp hdecl.1.1
  have hq : s.ty.quarantine = declaredQuarantine p i s := Classical.not_not.mp hdecl.1.2
  have hrest : ∀ (db : Bool), db = (match s.ty.adapter with | .db .. => true | _ => false) →
      (do
        require (identifier s.name && !s.columns.isEmpty && (s.columns.map Column.name).Nodup && (s.columns.map Column.raw).Nodup)
        let a := s.ty.accepted.all
        let outcome := admissionOutcome s
        require (a.within p.tags && s.ty.accepted.outcome == outcome)
        if let .https host path _ mode _ := s.ty.adapter then
          require (!host.isEmpty && path.startsWith "/" && match mode with
            | .single _ => true
            | .pageNumber _ size _ _ cap => size > 0 && cap > 0
            | .cursor _ _ _ cap | .linkHeader _ cap => cap > 0)
        for k in s.keys do
          require (!k.isEmpty)
          discard <| s.ty.accepted.labels k
          for n in k do require (!(← s.ty.accepted.lookup n).ty.nullable)
        if db then require (s.ty.accepted.order.join (← s.ty.accepted.labels (s.keys.headD s.ty.accepted.names)) == s.ty.accepted.order)
        for col in s.columns do
          require (identifier col.name && (db || (col.label.join s.ty.accepted.membership == s.ty.accepted.membership &&
            col.label.join s.ty.accepted.order == s.ty.accepted.order)) && col.risk != Risk.fannedOut && (!col.person || !col.ty.nullable))
          if let some e := col.predicate then require (validExpr s.ty.accepted.fields e && e.ty == (⟨.bool,false⟩ : ScalarTy))
        if let some c := ctx then
          let target := match s.ty.adapter with
            | .db d n => some (Target.db d n)
            | .file path => some (Target.file path)
            | .https .. => none
          match target with
          | none => discard <| httpsKeys c s.ty.adapter outcome
          | some x =>
            unless c.grants.any (fun | .allowRead y ts => x == y && a.within ts | _ => false) do throw Code.denied) = .ok () →
      (s.columns.map Column.name).Nodup ∧
      (db = true → ∃ ol, s.ty.accepted.labels (s.keys.headD s.ty.accepted.names) = .ok ol ∧
        s.ty.accepted.order.join ol = s.ty.accepted.order) ∧
      (∀ col ∈ s.columns,
        (db = false → col.label.join s.ty.accepted.membership = s.ty.accepted.membership ∧
          col.label.join s.ty.accepted.order = s.ty.accepted.order) ∧
        ∀ e, col.predicate = some e → validExpr s.ty.accepted.fields e = true ∧ e.ty = ⟨.bool,false⟩) := by
    intro db hdb hdo
    obtain ⟨_,hreq1,hdo⟩ := ok_bind hdo
    have hnd : (s.columns.map Column.name).Nodup := by
      unfold require at hreq1; split at hreq1 <;> try cases hreq1
      rename_i hc; simp only [Bool.and_eq_true] at hc
      exact decide_eq_true_iff.mp hc.1.2
    obtain ⟨_,_,hdo⟩ := ok_bind hdo
    have hpost : (do
        for k in s.keys do
          require (!k.isEmpty)
          discard <| s.ty.accepted.labels k
          for n in k do require (!(← s.ty.accepted.lookup n).ty.nullable)
        if db then require (s.ty.accepted.order.join (← s.ty.accepted.labels (s.keys.headD s.ty.accepted.names)) == s.ty.accepted.order)
        for col in s.columns do
          require (identifier col.name && (db || (col.label.join s.ty.accepted.membership == s.ty.accepted.membership &&
            col.label.join s.ty.accepted.order == s.ty.accepted.order)) && col.risk != Risk.fannedOut && (!col.person || !col.ty.nullable))
          if let some e := col.predicate then require (validExpr s.ty.accepted.fields e && e.ty == (⟨.bool,false⟩ : ScalarTy))
        if let some c := ctx then
          let target := match s.ty.adapter with
            | .db d n => some (Target.db d n)
            | .file path => some (Target.file path)
            | .https .. => none
          match target with
          | none => discard <| httpsKeys c s.ty.adapter (admissionOutcome s)
          | some x =>
            unless c.grants.any (fun | .allowRead y ts => x == y && s.ty.accepted.all.within ts | _ => false) do throw Code.denied) = .ok () := by
      cases had : s.ty.adapter with
      | db _ _ | file _ => simpa [had] using hdo
      | https _ _ _ _ _ =>
        simp only [had] at hdo
        obtain ⟨_,_,hdo⟩ := ok_bind hdo
        simpa [had] using hdo
    obtain ⟨_,_,hpost⟩ := ok_bind hpost
    have hcols_fn : ∀ (cs : List Column),
        (forIn cs PUnit.unit fun (col : Column) _ => do
          require (identifier col.name && (db ||
            (col.label.join s.ty.accepted.membership == s.ty.accepted.membership &&
              col.label.join s.ty.accepted.order == s.ty.accepted.order)) &&
            col.risk != Risk.fannedOut && (!col.person || !col.ty.nullable))
          match col.predicate with
          | some e => do
            require (validExpr s.ty.accepted.fields e && e.ty == (⟨.bool,false⟩ : ScalarTy))
            pure (ForInStep.yield PUnit.unit)
          | _ => pure (ForInStep.yield PUnit.unit)) = .ok () →
        ∀ c ∈ cs,
          (db = false → c.label.join s.ty.accepted.membership = s.ty.accepted.membership ∧
            c.label.join s.ty.accepted.order = s.ty.accepted.order) ∧
          ∀ e, c.predicate = some e → validExpr s.ty.accepted.fields e = true ∧ e.ty = ⟨.bool,false⟩ := by
      intro cs
      induction cs with
      | nil => intro _ _ hc; cases hc
      | cons c rest ih =>
        intro hfor x hx
        rw [List.forIn_cons] at hfor
        obtain ⟨step,hstep,hfor⟩ := ok_bind hfor
        obtain ⟨_,hr,hstep⟩ := ok_bind hstep
        cases hcp : c.predicate with
        | none =>
          simp only [hcp,Pure.pure,Except.pure,Except.ok.injEq] at hstep
          subst hstep; dsimp only at hfor
          rcases List.mem_cons.mp hx with rfl|htl
          · constructor
            · intro hndb
              unfold require at hr; split at hr <;> try cases hr
              rename_i hc; simp only [hndb,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hc
              exact hc.1.1.2
            · intro e hpe; rw [hcp] at hpe; cases hpe
          · exact ih hfor x htl
        | some e0 =>
          simp only [hcp] at hstep
          obtain ⟨_,hp,hstep⟩ := ok_bind hstep
          simp only [Pure.pure,Except.pure,Except.ok.injEq] at hstep
          subst hstep; dsimp only at hfor
          rcases List.mem_cons.mp hx with rfl|htl
          · constructor
            · intro hndb
              unfold require at hr; split at hr <;> try cases hr
              rename_i hc; simp only [hndb,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hc
              exact hc.1.1.2
            · intro e hpe
              rw [hcp] at hpe; cases hpe
              unfold require at hp; split at hp <;> try cases hp
              rename_i hc; simp only [Bool.and_eq_true,beq_iff_eq] at hc
              exact hc
          · exact ih hfor x htl
    cases db with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at hpost
      obtain ⟨w,hcols,_⟩ := ok_bind hpost; cases w
      exact ⟨hnd,(fun h => by cases h),hcols_fn s.columns hcols⟩
    | true =>
      simp only [↓reduceIte] at hpost
      obtain ⟨ol,hol,hpost⟩ := ok_bind hpost
      obtain ⟨_,hreq,hpost⟩ := ok_bind hpost
      obtain ⟨w,hcols,_⟩ := ok_bind hpost; cases w
      have heq : s.ty.accepted.order.join ol = s.ty.accepted.order := by
        unfold require at hreq; split at hreq <;> try cases hreq
        rename_i h; exact beq_iff_eq.mp h
      exact ⟨hnd,(fun _ => ⟨ol,hol,heq⟩),hcols_fn s.columns hcols⟩
  obtain ⟨hnd,ho,hc⟩ := hrest _ rfl h
  exact ⟨hfs,hq,hnd,ho,hc⟩

private theorem non_db_all_trusted {p : Program} {i : Nat} {s : Source} {ctx : Option Context}
    (hchk : checkSource p i s ctx = .ok ())
    (hndb : (match s.ty.adapter with | .db .. => true | _ => false) = false)
    (hm : s.ty.accepted.membership.trust = .trusted) :
    ∀ f ∈ s.ty.accepted.fields, f.label.trust = .trusted := by
  obtain ⟨hfs,_,_,_,hcols⟩ := checkSource_trust_facts hchk
  intro f hf
  rw [hfs] at hf; unfold declaredFields at hf
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
  have hcm := ((hcols c hc).1 hndb).1
  have : (c.label.join s.ty.accepted.membership).trust = .trusted := by rw [hcm,hm]
  exact (trust_join_eq _ _).mp this |>.1

private theorem non_db_records_eq {p : Program} {i : Nat} {s : Source} {ctx : Option Context}
    (hchk : checkSource p i s ctx = .ok ())
    (hndb : (match s.ty.adapter with | .db .. => true | _ => false) = false)
    (hm : s.ty.accepted.membership.trust = .trusted)
    {rs₁ rs₂ : List Record}
    (hmap : rs₁.map (trustedRecord s.ty.accepted) = rs₂.map (trustedRecord s.ty.accepted)) :
    rs₁ = rs₂ := by
  have hall := non_db_all_trusted hchk hndb hm
  have hrec : ∀ r₁ r₂, trustedRecord s.ty.accepted r₁ = trustedRecord s.ty.accepted r₂ → r₁ = r₂ := by
    intro r₁ r₂ heq
    cases r₁ with
    | invalid n₁ k₁ =>
      cases r₂ with
      | invalid n₂ k₂ => simp [trustedRecord,hm] at heq; rw [heq.1,heq.2]
      | row vs₂ =>
        simp only [trustedRecord,hm,beq_self_eq_true,↓reduceIte] at heq
        split at heq <;> cases heq
    | row vs₁ =>
      cases r₂ with
      | invalid n₂ k₂ =>
        simp only [trustedRecord,hm,beq_self_eq_true,↓reduceIte] at heq
        split at heq <;> cases heq
      | row vs₂ =>
        unfold trustedRecord at heq; dsimp only at heq
        by_cases h1 : vs₁.length = s.ty.accepted.fields.length
        · by_cases h2 : vs₂.length = s.ty.accepted.fields.length
          · simp only [h1,h2,beq_self_eq_true,↓reduceIte,Record.row.injEq] at heq
            rw [projRow_full trustLevel h1 (fun f hf => by simp [trustLevel,hall f hf]),
              projRow_full trustLevel h2 (fun f hf => by simp [trustLevel,hall f hf])] at heq
            rw [heq]
          · have h2b : (vs₂.length == s.ty.accepted.fields.length) = false := beq_false_of_ne h2
            simp only [h1,beq_self_eq_true,h2b,Bool.false_eq_true,hm,↓reduceIte,Record.row.injEq] at heq
            rw [projRow_full trustLevel h1 (fun f hf => by simp [trustLevel,hall f hf])] at heq
            rw [← heq] at h2; exact absurd h1 h2
        · have h1b : (vs₁.length == s.ty.accepted.fields.length) = false := beq_false_of_ne h1
          by_cases h2 : vs₂.length = s.ty.accepted.fields.length
          · simp only [h1b,Bool.false_eq_true,h2,beq_self_eq_true,hm,↓reduceIte,Record.row.injEq] at heq
            rw [projRow_full trustLevel h2 (fun f hf => by simp [trustLevel,hall f hf])] at heq
            rw [heq] at h1; exact absurd h2 h1
          · have h2b : (vs₂.length == s.ty.accepted.fields.length) = false := beq_false_of_ne h2
            simp only [h1b,h2b,Bool.false_eq_true,hm,↓reduceIte] at heq
            exact heq
  induction rs₁ generalizing rs₂ with
  | nil => cases rs₂ <;> simp at hmap ⊢
  | cons x xs ih =>
    cases rs₂ with
    | nil => simp at hmap
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hmap
      rw [hrec x y hmap.1,ih hmap.2]

private theorem aligned_of_db_conform {p : Program} {i : Nat} {s : Source}
    (hfs : s.ty.accepted.fields = declaredFields p i s)
    {vs : List Value} (hcf : dbRecordConform s (.row vs)) :
    aligned s.ty.accepted.fields vs := by
  obtain ⟨hlen,hzip⟩ := hcf
  have hfl : s.ty.accepted.fields.length = s.columns.length := by rw [hfs]; simp [declaredFields]
  refine ⟨by omega,fun pair hpair => ?_⟩
  obtain ⟨k,hk,heq⟩ := List.mem_iff_getElem.mp hpair
  have hkl : k < s.columns.length := by simp [hfl] at hk; omega
  have hkv : k < vs.length := by omega
  have hkf : k < s.ty.accepted.fields.length := by omega
  have hpair_eq : pair = (s.ty.accepted.fields[k]'hkf,vs[k]'hkv) := by
    rw [← heq,List.getElem_zip]
  rw [hpair_eq]
  have hcol_mem : (s.columns[k]'hkl,vs[k]'hkv) ∈ s.columns.zip vs := by
    rw [List.mem_iff_getElem]
    exact ⟨k,by simp; omega,by rw [List.getElem_zip]⟩
  have hcty : (s.ty.accepted.fields[k]'hkf).ty = (s.columns[k]'hkl).ty := by
    have hmap : s.ty.accepted.fields.map Field.ty = s.columns.map Column.ty := by
      rw [hfs]; simp [declaredFields,List.map_map,Function.comp_def]
    have h1 := congrArg (·[k]?) hmap
    simp only [List.getElem?_map,List.getElem?_eq_getElem hkf,List.getElem?_eq_getElem hkl,Option.map_some] at h1
    exact Option.some.inj h1
  have hcv := hzip _ hcol_mem
  rw [hcty]; exact ⟨hcv.1.symm,hcv.2⟩

private theorem classify_db_row {s : Source} {r : Record} {vs : List Value}
    (h : classify s r = .ok (.inr vs)) :
    r = .row vs ∧ dbRecordConform s (.row vs) := by
  cases r with
  | invalid n k =>
    unfold classify at h; dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h
  | row ws =>
    unfold classify at h; dsimp only at h
    split at h
    · cases h
    · rename_i hlen
      cases hf : (s.columns.zip ws).find? (fun (c,v) => c.ty != v.ty || !decide (conforms c.ty v.payload)) with
      | some p => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        cases hc : constraintFailure (s.ty.accepted.names.zip ws) s.columns with
        | error _ => rw [hc] at h; cases h
        | ok opt =>
          rw [hc] at h
          cases opt with
          | some _ => cases h
          | none =>
            injection h with h; injection h with h; subst h
            refine ⟨rfl,by simpa using hlen,?_⟩
            intro pair hmem
            have hnf := List.find?_eq_none.mp hf pair hmem
            simp only [Bool.or_eq_true,bne_iff_ne,Bool.not_eq_true',decide_eq_false_iff_not,not_or] at hnf
            exact ⟨Classical.not_not.mp hnf.1,Classical.not_not.mp hnf.2⟩

private theorem collectRows_db_proj {p : Program} {idx : Nat} {s : Source} (db : Bool) (hdb : db = true)
    (hfs : s.ty.accepted.fields = declaredFields p idx s)
    {i : Nat} {g₁ g₂ b₁ b₂ : Rows} {rs₁ rs₂ : List Record} {o₁ o₂ b₁' b₂' : Rows}
    (hmap : rs₁.map (trustedRecord s.ty.accepted) = rs₂.map (trustedRecord s.ty.accepted))
    (hg : g₁.map (projRow trustLevel s.ty.accepted.fields) = g₂.map (projRow trustLevel s.ty.accepted.fields))
    (hg₁_t : ∀ r ∈ g₁, aligned s.ty.accepted.fields r)
    (hg₂_t : ∀ r ∈ g₂, aligned s.ty.accepted.fields r)
    (hc₁ : collectRows s db i g₁ b₁ rs₁ = .ok (o₁,b₁'))
    (hc₂ : collectRows s db i g₂ b₂ rs₂ = .ok (o₂,b₂')) :
    ∃ f₁ f₂,
      o₁ = orderedRows s true f₁ ∧ o₂ = orderedRows s true f₂ ∧
      f₁.map (projRow trustLevel s.ty.accepted.fields) = f₂.map (projRow trustLevel s.ty.accepted.fields) ∧
      (∀ r ∈ f₁, aligned s.ty.accepted.fields r) ∧ (∀ r ∈ f₂, aligned s.ty.accepted.fields r) := by
  subst hdb
  induction rs₁ generalizing i g₁ g₂ rs₂ with
  | nil =>
    cases rs₂ with
    | nil =>
      unfold collectRows at hc₁ hc₂; cases hc₁; cases hc₂
      exact ⟨g₁,g₂,rfl,rfl,hg,hg₁_t,hg₂_t⟩
    | cons _ _ => simp at hmap
  | cons r₁ rest₁ ih =>
    cases rs₂ with
    | nil => simp at hmap
    | cons r₂ rest₂ =>
      simp only [List.map_cons,List.cons.injEq] at hmap
      unfold collectRows at hc₁ hc₂
      cases hi₁ : insertRow s true i g₁ b₁ r₁ with
      | error _ => rw [hi₁] at hc₁; cases hc₁
      | ok p₁ =>
        rw [hi₁] at hc₁
        cases hi₂ : insertRow s true i g₂ b₂ r₂ with
        | error _ => rw [hi₂] at hc₂; cases hc₂
        | ok p₂ =>
          rw [hi₂] at hc₂
          unfold insertRow at hi₁ hi₂
          cases hcl₁ : classify s r₁ with
          | error _ => rw [hcl₁] at hi₁; cases hi₁
          | ok sum₁ =>
            rw [hcl₁] at hi₁
            cases sum₁ with
            | inl _ => cases hi₁
            | inr vs₁ =>
              cases hcl₂ : classify s r₂ with
              | error _ => rw [hcl₂] at hi₂; cases hi₂
              | ok sum₂ =>
                rw [hcl₂] at hi₂
                cases sum₂ with
                | inl _ => cases hi₂
                | inr vs₂ =>
                  dsimp only at hi₁ hi₂
                  split at hi₁
                  · cases hi₁
                  · injection hi₁ with hp₁; subst hp₁
                    split at hi₂
                    · cases hi₂
                    · injection hi₂ with hp₂; subst hp₂
                      dsimp only at hc₁ hc₂
                      obtain ⟨hr₁,hcf₁⟩ := classify_db_row hcl₁
                      obtain ⟨hr₂,hcf₂⟩ := classify_db_row hcl₂
                      subst hr₁; subst hr₂
                      have hal₁ := aligned_of_db_conform hfs hcf₁
                      have hal₂ := aligned_of_db_conform hfs hcf₂
                      have hpeq : projRow trustLevel s.ty.accepted.fields vs₁ =
                          projRow trustLevel s.ty.accepted.fields vs₂ := by
                        have hl1 : vs₁.length = s.ty.accepted.fields.length := hal₁.1
                        have hl2 : vs₂.length = s.ty.accepted.fields.length := hal₂.1
                        have hm1 := hmap.1
                        simp only [trustedRecord,hl1,hl2,beq_self_eq_true,↓reduceIte,Record.row.injEq] at hm1
                        exact hm1
                      have hcons : (vs₁ :: g₁).map (projRow trustLevel s.ty.accepted.fields) =
                          (vs₂ :: g₂).map (projRow trustLevel s.ty.accepted.fields) := by
                        simp only [List.map_cons,hpeq,hg]
                      exact ih hmap.2 hcons
                        (fun r hr => by rcases List.mem_cons.mp hr with rfl|ht; exact hal₁; exact hg₁_t r ht)
                        (fun r hr => by rcases List.mem_cons.mp hr with rfl|ht; exact hal₂; exact hg₂_t r ht)
                        hc₁ hc₂

private theorem orderedRows_db_proj {p : Program} {i : Nat} {s : Source} {ctx : Option Context}
    (hchk : checkSource p i s ctx = .ok ())
    (hdb : (match s.ty.adapter with | .db .. => true | _ => false) = true)
    {f₁ f₂ : Rows}
    (hf₁ : ∀ r ∈ f₁, aligned s.ty.accepted.fields r)
    (hf₂ : ∀ r ∈ f₂, aligned s.ty.accepted.fields r)
    (heq : f₁.map (projRow trustLevel s.ty.accepted.fields) = f₂.map (projRow trustLevel s.ty.accepted.fields)) :
    projTable trustLevel s.ty.accepted (orderedRows s true f₁) (orderedRows s true f₂) := by
  obtain ⟨hfs,_,hnd,hdb_ord,_⟩ := checkSource_trust_facts hchk
  obtain ⟨ol,hol,hjoin⟩ := hdb_ord hdb
  have hnames_nd : s.ty.accepted.names.Nodup := by
    unfold TableTy.names; rw [hfs]; simp [declaredFields,List.map_map,Function.comp_def]; exact hnd
  have ht₁ : typedBag s.ty.accepted f₁.reverse :=
    ⟨hnames_nd,fun r hr => hf₁ r (List.mem_reverse.mp hr)⟩
  have ht₂ : typedBag s.ty.accepted f₂.reverse :=
    ⟨hnames_nd,fun r hr => hf₂ r (List.mem_reverse.mp hr)⟩
  have hrev : f₁.reverse.map (projRow trustLevel s.ty.accepted.fields) =
      f₂.reverse.map (projRow trustLevel s.ty.accepted.fields) := by
    rw [List.map_reverse,List.map_reverse,heq]
  have hmap_ord : ((s.keys.headD s.ty.accepted.names).map Order.asc).map Order.name =
      s.keys.headD s.ty.accepted.names := by
    rw [List.map_map]; simp [Function.comp_def,Order.name]
  unfold orderedRows
  simp only [↓reduceIte]
  intro hmem
  cases hord : trustLevel.keep s.ty.accepted.order with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    have p1 := (List.mergeSort_perm f₁.reverse (fun a b => rowOrder s.ty.accepted.names a b ((s.keys.headD s.ty.accepted.names).map Order.asc) != .gt)).map (projRow trustLevel s.ty.accepted.fields)
    have p2 := (List.mergeSort_perm f₂.reverse (fun a b => rowOrder s.ty.accepted.names a b ((s.keys.headD s.ty.accepted.names).map Order.asc) != .gt)).map (projRow trustLevel s.ty.accepted.fields)
    rw [hrev] at p1
    exact p1.trans p2.symm
  | true =>
    simp only [↓reduceIte]
    have hprev : projTable trustLevel s.ty.accepted f₁.reverse f₂.reverse := by
      intro _
      simp only [hord,↓reduceIte]; exact hrev
    let outTy : TableTy := {s.ty.accepted with order := s.ty.accepted.axes.join ol}
    have hsort := projTable_sort trustLevel (out := outTy) ht₁ ht₂ rfl rfl rfl (hmap_ord ▸ hol) hprev hmem
    have hko : trustLevel.keep outTy.order = true := by
      simp only [outTy,TableTy.axes,trustLevel.keep_join_iff]
      have holt : trustLevel.keep ol = true := by
        rw [← hjoin,trustLevel.keep_join_iff] at hord; exact hord.2
      exact ⟨⟨hmem,hord⟩,holt⟩
    simpa [outTy,hko] using hsort

theorem admitRows_trust {p : Program} {i : Nat} {s : Source} {ctx : Option Context} {a b : Input}
    {g₁ b₁ g₂ b₂ : Rows}
    (hchk : checkSource p i s ctx = .ok ())
    (ht : trustedInput s a b)
    (h₁ : admitRows s (inputRecords a) = .ok (g₁,b₁))
    (h₂ : admitRows s (inputRecords b) = .ok (g₂,b₂)) :
    projTable trustLevel s.ty.accepted g₁ g₂ ∧
    ∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy b₁ b₂ := by
  obtain ⟨hfs,hq,_,_,_⟩ := checkSource_trust_facts hchk
  cases hm : s.ty.accepted.membership.trust with
  | untrusted =>
    refine ⟨fun h => by simp [trustLevel,hm] at h,fun badTy hbq => ?_⟩
    rw [hq] at hbq
    unfold declaredQuarantine at hbq
    cases ha : s.ty.adapter <;> simp [ha] at hbq
    all_goals subst hbq; exact fun h => by simp [trustLevel,hm] at h
  | trusted =>
    obtain ⟨hmap,_⟩ := ht hm
    cases ha : s.ty.adapter with
    | db d tbl =>
      have hdb : (match s.ty.adapter with | .db .. => true | _ => false) = true := by simp [ha]
      unfold admitRows at h₁ h₂
      simp only [ha] at h₁ h₂
      obtain ⟨f₁,f₂,rfl,rfl,heq,hf₁,hf₂⟩ :=
        collectRows_db_proj true rfl hfs hmap rfl (fun _ h => by cases h) (fun _ h => by cases h) h₁ h₂
      refine ⟨orderedRows_db_proj hchk hdb hf₁ hf₂ heq,fun badTy hbq => ?_⟩
      rw [hq] at hbq; simp [declaredQuarantine,ha] at hbq
    | file path =>
      have hndb : (match s.ty.adapter with | .db .. => true | _ => false) = false := by simp [ha]
      have hreq := non_db_records_eq hchk hndb hm hmap
      rw [hreq] at h₁; rw [h₁] at h₂; cases h₂
      exact ⟨projTable_refl trustLevel _ _,fun _ _ => projTable_refl trustLevel _ _⟩
    | https host path cred mode keys =>
      have hndb : (match s.ty.adapter with | .db .. => true | _ => false) = false := by simp [ha]
      have hreq := non_db_records_eq hchk hndb hm hmap
      rw [hreq] at h₁; rw [h₁] at h₂; cases h₂
      exact ⟨projTable_refl trustLevel _ _,fun _ _ => projTable_refl trustLevel _ _⟩

private theorem constraintFailure_eq {fs : List Field} {r₁ r₂ : List Value} {cs : List Column}
    (hal₁ : aligned fs r₁) (hal₂ : aligned fs r₂)
    (heq : projRow trustLevel fs r₁ = projRow trustLevel fs r₂)
    (hvalid : ∀ c ∈ cs, ∀ e, c.predicate = some e → validExpr fs e = true ∧ e.ty = ⟨.bool,false⟩)
    (hctrl : ∀ c ∈ cs, ∀ e, c.predicate = some e → e.label.trust = .trusted ∧ e.failure.trust = .trusted)
    (htr : rowConstraintTrace (fs.map Field.name) r₁ cs = rowConstraintTrace (fs.map Field.name) r₂ cs) :
    constraintFailure ((fs.map Field.name).zip r₁) cs = constraintFailure ((fs.map Field.name).zip r₂) cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold constraintFailure
    unfold rowConstraintTrace at htr
    cases hp : c.predicate with
    | none =>
      simp only [hp] at htr ⊢
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
        (fun x hx => hctrl x (List.mem_cons_of_mem _ hx)) htr
    | some e =>
      simp only [hp] at htr ⊢
      obtain ⟨hv,_⟩ := hvalid c List.mem_cons_self e hp
      obtain ⟨hltr,hftr⟩ := hctrl c List.mem_cons_self e hp
      have huf := unvalidated_fail_le_failure hv hftr
      simp only [List.cons.injEq] at htr
      have hni := expr_ni_trust hal₁ hal₂ heq hv htr.1
      cases ev₁ : evalExpr ((fs.map Field.name).zip r₁) e with
      | error code =>
        have ev₂ := (hni.2 huf code).mp ev₁
        simp [ev₂,Bind.bind,Except.bind]
      | ok v₁ =>
        cases ev₂ : evalExpr ((fs.map Field.name).zip r₂) e with
        | error code =>
          have contra := (hni.2 huf code).mpr ev₂
          rw [ev₁] at contra; cases contra
        | ok v₂ =>
          have hv_eq := hni.1 hltr v₁ v₂ ev₁ ev₂
          subst hv_eq
          rcases v₁ with ⟨vty,vp⟩
          simp only [ev₁,ev₂] at htr ⊢
          cases hbool : vp == .bool true with
          | false =>
            have hne : (vp != .bool true) = true := by simpa [bne] using hbool
            simp [hne,Bind.bind,Except.bind]
          | true =>
            have heqb : vp = .bool true := beq_iff_eq.mp hbool
            subst heqb
            simp only [bne_self_eq_false,Bool.false_eq_true,↓reduceIte,Bind.bind,Except.bind]
            exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
              (fun x hx => hctrl x (List.mem_cons_of_mem _ hx)) htr.2

private theorem collectRows_db_control_eq {p : Program} {idx : Nat} {s : Source} {ctx : Option Context}
    (db : Bool) (hdb : db = true)
    (hchk : checkSource p idx s ctx = .ok ())
    (hdb_ad : (match s.ty.adapter with | .db .. => true | _ => false) = true)
    (hctrl : sourceControlTrusted s = true)
    {i : Nat} {g₁ g₂ : Rows} {rs₁ rs₂ : List Record}
    (hmap : rs₁.map (trustedRecord s.ty.accepted) = rs₂.map (trustedRecord s.ty.accepted))
    (hcf₁ : ∀ r ∈ rs₁, dbRecordConform s r) (hcf₂ : ∀ r ∈ rs₂, dbRecordConform s r)
    (htr : rs₁.map (fun | .row vs => rowConstraintTrace s.ty.accepted.names vs s.columns | .invalid _ _ => []) =
           rs₂.map (fun | .row vs => rowConstraintTrace s.ty.accepted.names vs s.columns | .invalid _ _ => []))
    (hg : g₁.map (projRow trustLevel s.ty.accepted.fields) = g₂.map (projRow trustLevel s.ty.accepted.fields))
    (hg₁ : ∀ r ∈ g₁, aligned s.ty.accepted.fields r) (hg₂ : ∀ r ∈ g₂, aligned s.ty.accepted.fields r) :
    (∃ e, collectRows s db i g₁ [] rs₁ = .error e ∧ collectRows s db i g₂ [] rs₂ = .error e) ∨
    (∃ o₁ o₂, collectRows s db i g₁ [] rs₁ = .ok (o₁,[]) ∧ collectRows s db i g₂ [] rs₂ = .ok (o₂,[]) ∧
      projTable trustLevel s.ty.accepted o₁ o₂) := by
  subst hdb
  obtain ⟨hfs,_,_,_,hcols⟩ := checkSource_trust_facts hchk
  have hfl : s.ty.accepted.fields.length = s.columns.length := by rw [hfs]; simp [declaredFields]
  have hctrl' : s.ty.accepted.axes.trust = .trusted ∧
      (∀ k ∈ s.keys, ∃ l, s.ty.accepted.labels k = .ok l ∧ l.trust = .trusted) ∧
      (∀ c ∈ s.columns, ∀ e, c.predicate = some e → e.label.trust = .trusted ∧ e.failure.trust = .trusted) := by
    unfold sourceControlTrusted at hctrl
    cases ha : s.ty.adapter <;> simp [ha] at hdb_ad hctrl
    refine ⟨hctrl.1.1,fun k hk => ?_,fun c hc e hpe => ?_⟩
    · have := hctrl.1.2 k hk
      unfold labelTrusted at this
      cases hl : s.ty.accepted.labels k with
      | error _ => rw [hl] at this; cases this
      | ok l => rw [hl] at this; exact ⟨l,rfl,by simpa using this⟩
    · have := hctrl.2 c hc; rw [hpe] at this; simpa using this
  have hm : s.ty.accepted.membership.trust = .trusted :=
    ((trust_join_eq _ _).mp hctrl'.1).1
  induction rs₁ generalizing i g₁ g₂ rs₂ with
  | nil =>
    cases rs₂ with
    | nil =>
      right; unfold collectRows
      exact ⟨orderedRows s true g₁,orderedRows s true g₂,rfl,rfl,orderedRows_db_proj hchk hdb_ad hg₁ hg₂ hg⟩
    | cons _ _ => simp at hmap
  | cons r₁ rest₁ ih =>
    cases rs₂ with
    | nil => simp at hmap
    | cons r₂ rest₂ =>
      simp only [List.map_cons,List.cons.injEq] at hmap htr
      unfold collectRows
      have hrc₁ := hcf₁ r₁ List.mem_cons_self
      have hrc₂ := hcf₂ r₂ List.mem_cons_self
      cases r₁ with
      | invalid n₁ k₁ =>
        cases r₂ with
        | row vs₂ =>
          have h2 : vs₂.length = s.ty.accepted.fields.length := by rw [hfl]; exact hrc₂.1
          simp [trustedRecord,hm,h2] at hmap
        | invalid n₂ k₂ =>
          simp [trustedRecord,hm] at hmap
          obtain ⟨rfl,rfl⟩ := hmap.1
          cases hcl : classify s (.invalid n₁ k₁) with
          | error e =>
            left; exact ⟨e,by unfold insertRow; rw [hcl],by unfold insertRow; rw [hcl]⟩
          | ok sum =>
            cases sum with
            | inl err =>
              left; exact ⟨err.2,by unfold insertRow; rw [hcl]; rfl,by unfold insertRow; rw [hcl]; rfl⟩
            | inr vs => exact absurd (classify_db_row hcl).1 (by intro hc; cases hc)
      | row vs₁ =>
        cases r₂ with
        | invalid n₂ k₂ =>
          have h1 : vs₁.length = s.ty.accepted.fields.length := by rw [hfl]; exact hrc₁.1
          simp [trustedRecord,hm,h1] at hmap
        | row vs₂ =>
          have hal₁ := aligned_of_db_conform hfs hrc₁
          have hal₂ := aligned_of_db_conform hfs hrc₂
          have hpeq : projRow trustLevel s.ty.accepted.fields vs₁ =
              projRow trustLevel s.ty.accepted.fields vs₂ := by
            have hl1 : vs₁.length = s.ty.accepted.fields.length := hal₁.1
            have hl2 : vs₂.length = s.ty.accepted.fields.length := hal₂.1
            have hm1 := hmap.1
            simp only [trustedRecord,hl1,hl2,beq_self_eq_true,↓reduceIte,Record.row.injEq] at hm1
            exact hm1
          have hfind_none : ∀ (vs : List Value), dbRecordConform s (.row vs) →
              (s.columns.zip vs).find? (fun (c,v) => c.ty != v.ty || !decide (conforms c.ty v.payload)) = none := by
            intro vs hcf
            rw [List.find?_eq_none]
            intro pair hmem
            obtain ⟨ht,hc⟩ := hcf.2 pair hmem
            simp only [ht,bne_self_eq_false,Bool.false_or,Bool.not_eq_true',decide_eq_false_iff_not]
            rw [← ht]; exact Classical.not_not.mpr hc
          have hcl_eq : classify s (.row vs₁) = .ok (.inr vs₁) ∧ classify s (.row vs₂) = .ok (.inr vs₂) ∨
              (∃ err, classify s (.row vs₁) = .ok (.inl err) ∧ classify s (.row vs₂) = .ok (.inl err)) ∨
              (∃ e, classify s (.row vs₁) = .error e ∧ classify s (.row vs₂) = .error e) := by
            unfold classify; dsimp only
            have hl1 : (vs₁.length != s.columns.length) = false := by simp [hrc₁.1]
            have hl2 : (vs₂.length != s.columns.length) = false := by simp [hrc₂.1]
            rw [hl1,hl2]; simp only [Bool.false_eq_true,↓reduceIte,hfind_none vs₁ hrc₁,hfind_none vs₂ hrc₂]
            have hcf_eq := constraintFailure_eq hal₁ hal₂ hpeq
              (fun c hc => (hcols c hc).2) hctrl'.2.2 htr.1
            unfold TableTy.names
            rw [hcf_eq]
            cases constraintFailure ((s.ty.accepted.fields.map Field.name).zip vs₂) s.columns with
            | error e => exact Or.inr (Or.inr ⟨e,rfl,rfl⟩)
            | ok opt =>
              cases opt with
              | none => exact Or.inl ⟨rfl,rfl⟩
              | some err => exact Or.inr (Or.inl ⟨err,rfl,rfl⟩)
          rcases hcl_eq with ⟨hc1,hc2⟩ | ⟨⟨n,k⟩,hc1,hc2⟩ | ⟨e,hc1,hc2⟩
          · unfold insertRow
            rw [hc1,hc2]; dsimp only
            have hdup_eq : (s.keys.any fun key => g₁.any fun row =>
                project s.ty.accepted.names key row == project s.ty.accepted.names key vs₁) =
              (s.keys.any fun key => g₂.any fun row =>
                project s.ty.accepted.names key row == project s.ty.accepted.names key vs₂) := by
              have hkey_any : ∀ k ∈ s.keys,
                  (g₁.any fun row => project s.ty.accepted.names k row == project s.ty.accepted.names k vs₁) =
                  (g₂.any fun row => project s.ty.accepted.names k row == project s.ty.accepted.names k vs₂) := by
                intro k hk
                obtain ⟨lk,hlk,hlkt⟩ := hctrl'.2.1 k hk
                have hvs_k : project s.ty.accepted.names k vs₁ = project s.ty.accepted.names k vs₂ :=
                  projRow_project trustLevel hlk (by simp [trustLevel,hlkt]) hal₁.1 hal₂.1 hpeq
                have hmap_k : g₁.map (project s.ty.accepted.names k) = g₂.map (project s.ty.accepted.names k) := by
                  have hlen_g : g₁.length = g₂.length := by have := congrArg List.length hg; simpa using this
                  apply List.ext_getElem (by simp [hlen_g])
                  intro j hj1 hj2
                  simp only [List.getElem_map]
                  have h1 : j < g₁.length := by simpa using hj1
                  have h2 : j < g₂.length := by simpa using hj2
                  have hpr : projRow trustLevel s.ty.accepted.fields (g₁[j]'h1) =
                      projRow trustLevel s.ty.accepted.fields (g₂[j]'h2) := by
                    have := congrArg (·[j]?) hg; simp [h1,h2] at this; exact this
                  exact projRow_project trustLevel hlk (by simp [trustLevel,hlkt])
                    (hg₁ _ (List.getElem_mem h1)).1 (hg₂ _ (List.getElem_mem h2)).1 hpr
                rw [Bool.eq_iff_iff]
                simp only [List.any_eq_true,beq_iff_eq]
                constructor
                · rintro ⟨row,hr,heq⟩
                  have hmem : project s.ty.accepted.names k row ∈ g₂.map (project s.ty.accepted.names k) := by
                    rw [← hmap_k]; exact List.mem_map.mpr ⟨row,hr,rfl⟩
                  obtain ⟨row₂,hr₂,heq₂⟩ := List.mem_map.mp hmem
                  exact ⟨row₂,hr₂,by rw [heq₂,heq,hvs_k]⟩
                · rintro ⟨row₂,hr₂,heq⟩
                  have hmem : project s.ty.accepted.names k row₂ ∈ g₁.map (project s.ty.accepted.names k) := by
                    rw [hmap_k]; exact List.mem_map.mpr ⟨row₂,hr₂,rfl⟩
                  obtain ⟨row,hr,heq₁⟩ := List.mem_map.mp hmem
                  exact ⟨row,hr,by rw [heq₁,heq,← hvs_k]⟩
              rw [Bool.eq_iff_iff]
              constructor
              · intro h
                obtain ⟨k,hk,h2⟩ := List.any_eq_true.mp h
                exact List.any_eq_true.mpr ⟨k,hk,(hkey_any k hk).symm.trans h2⟩
              · intro h
                obtain ⟨k,hk,h2⟩ := List.any_eq_true.mp h
                exact List.any_eq_true.mpr ⟨k,hk,(hkey_any k hk).trans h2⟩
            rw [hdup_eq]
            cases hd_b : (s.keys.any fun key => g₂.any fun row =>
                project s.ty.accepted.names key row == project s.ty.accepted.names key vs₂) with
            | true => left; exact ⟨.duplicate,rfl,rfl⟩
            | false =>
              simp only [Bool.false_eq_true,↓reduceIte]
              exact ih hmap.2
                (fun r hr => hcf₁ r (List.mem_cons_of_mem _ hr))
                (fun r hr => hcf₂ r (List.mem_cons_of_mem _ hr))
                htr.2 (by simp [hpeq,hg])
                (fun r hr => by rcases List.mem_cons.mp hr with rfl|ht; exact hal₁; exact hg₁ r ht)
                (fun r hr => by rcases List.mem_cons.mp hr with rfl|ht; exact hal₂; exact hg₂ r ht)
          · left; exact ⟨k,by unfold insertRow; rw [hc1]; rfl,by unfold insertRow; rw [hc2]; rfl⟩
          · left; exact ⟨e,by unfold insertRow; rw [hc1],by unfold insertRow; rw [hc2]⟩

theorem admitRows_control_eq {p : Program} {i : Nat} {s : Source} {ctx : Option Context} {a b : Input}
    (hchk : checkSource p i s ctx = .ok ())
    (hctrl : sourceControlTrusted s = true)
    (ht : trustedInput s a b)
    (hcf₁ : dbInputConform s a) (hcf₂ : dbInputConform s b)
    (htr : sourceConstraintTrace s a = sourceConstraintTrace s b) :
    (∃ e, admitRows s (inputRecords a) = .error e ∧ admitRows s (inputRecords b) = .error e) ∨
    (∃ g₁ b₁ g₂ b₂, admitRows s (inputRecords a) = .ok (g₁,b₁) ∧ admitRows s (inputRecords b) = .ok (g₂,b₂) ∧
      projTable trustLevel s.ty.accepted g₁ g₂ ∧
      ∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy b₁ b₂) := by
  have hm : s.ty.accepted.membership.trust = .trusted := by
    unfold sourceControlTrusted at hctrl
    cases ha : s.ty.adapter <;> simp [ha] at hctrl
    · exact ((trust_join_eq _ _).mp hctrl.1.1).1
    · exact ((trust_join_eq _ _).mp hctrl).1
    · exact ((trust_join_eq _ _).mp hctrl).1
  obtain ⟨hmap,_⟩ := ht hm
  cases ha : s.ty.adapter with
  | db d tbl =>
    have hdb : (match s.ty.adapter with | .db .. => true | _ => false) = true := by simp [ha]
    unfold dbInputConform at hcf₁ hcf₂; rw [ha] at hcf₁ hcf₂
    unfold sourceConstraintTrace at htr; rw [ha] at htr
    have hadm : ∀ rs, admitRows s rs = collectRows s true 1 [] [] rs := fun rs => by
      simp [admitRows,ha]
    rw [hadm,hadm]
    rcases collectRows_db_control_eq (g₁ := []) (g₂ := []) true rfl hchk hdb hctrl hmap hcf₁ hcf₂ htr rfl
      (fun _ h => by cases h) (fun _ h => by cases h) with ⟨e,he1,he2⟩ | ⟨o₁,o₂,ho1,ho2,hpr⟩
    · exact Or.inl ⟨e,he1,he2⟩
    · right
      refine ⟨o₁,[],o₂,[],ho1,ho2,hpr,fun badTy hbq => ?_⟩
      obtain ⟨_,hq,_,_,_⟩ := checkSource_trust_facts hchk
      rw [hq] at hbq; simp [declaredQuarantine,ha] at hbq
  | file path =>
    have hndb : (match s.ty.adapter with | .db .. => true | _ => false) = false := by simp [ha]
    have hreq := non_db_records_eq hchk hndb hm hmap
    rw [hreq]
    cases had : admitRows s (inputRecords b) with
    | error e => exact Or.inl ⟨e,rfl,rfl⟩
    | ok pair =>
      exact Or.inr ⟨pair.1,pair.2,pair.1,pair.2,rfl,rfl,
        projTable_refl trustLevel _ _,fun _ _ => projTable_refl trustLevel _ _⟩
  | https host path cred mode keys =>
    have hndb : (match s.ty.adapter with | .db .. => true | _ => false) = false := by simp [ha]
    have hreq := non_db_records_eq hchk hndb hm hmap
    rw [hreq]
    cases had : admitRows s (inputRecords b) with
    | error e => exact Or.inl ⟨e,rfl,rfl⟩
    | ok pair =>
      exact Or.inr ⟨pair.1,pair.2,pair.1,pair.2,rfl,rfl,
        projTable_refl trustLevel _ _,fun _ _ => projTable_refl trustLevel _ _⟩

end DanaCore
