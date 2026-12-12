import DanaCore.Soundness

namespace DanaCore

structure Level where
  keep : Label → Bool
  keep_bot : keep bottom = true
  keep_join : ∀ a b, keep (a.join b) = (keep a && keep b)

def confLevel (L : TagSet) : Level where
  keep := (·.within L)
  keep_bot := by simp [Label.within,bottom]
  keep_join a b := by
    apply Bool.eq_iff_iff.mpr
    simp [Label.within,Label.join,List.all_eq_true]
    grind

def trustLevel : Level where
  keep l := l.trust == .trusted
  keep_bot := rfl
  keep_join a b := by
    cases ha : a.trust <;> cases hb : b.trust <;> simp [Label.join,ha,hb]

theorem Level.keep_join_iff (lv : Level) (a b : Label) :
    lv.keep (a.join b) = true ↔ lv.keep a = true ∧ lv.keep b = true := by
  rw [lv.keep_join,Bool.and_eq_true]

theorem Level.keep_fold (lv : Level) (ls : List Label) (init : Label) :
    lv.keep (ls.foldl Label.join init) = true ↔
      lv.keep init = true ∧ ∀ l ∈ ls, lv.keep l = true := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,lv.keep_join_iff]
    simp [and_assoc]

theorem Level.keep_all (lv : Level) (t : TableTy) :
    lv.keep t.all = true ↔
      lv.keep t.membership = true ∧ lv.keep t.order = true ∧
      ∀ f ∈ t.fields, lv.keep f.label = true := by
  unfold TableTy.all TableTy.axes
  rw [← List.foldl_map (f := Field.label) (g := Label.join),lv.keep_fold,lv.keep_join_iff]
  simp [and_assoc]

theorem labels_member_found {t : TableTy} {ns : List String} {l : Label}
    (ok : t.labels ns = .ok l) :
    ∀ n ∈ ns, ∃ f, t.fields.find? (·.name == n) = some f := by
  unfold TableTy.labels at ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  suffices ∀ (xs : List String) (acc out : Label),
      xs.foldlM (fun l m => do return l.join (← t.lookup m).label) acc = .ok out →
      ∀ n ∈ xs, ∃ f, t.fields.find? (·.name == n) = some f from this ns bottom l ok
  intro xs
  induction xs with
  | nil => intro _ _ _ _ h; cases h
  | cons x xs ih =>
    intro acc out h n hm
    rw [List.foldlM_cons] at h
    obtain ⟨mid,step,rest⟩ := ok_bind h
    rcases List.mem_cons.mp hm with rfl|ht
    · unfold TableTy.lookup at step
      cases hf : t.fields.find? (·.name == n) with
      | none => simp [hf] at step; cases step
      | some f => exact ⟨f,rfl⟩
    · exact ih mid out rest n ht

theorem Level.keep_labels (lv : Level) {t : TableTy} {ns : List String} {l : Label}
    (ok : t.labels ns = .ok l) (kept : lv.keep l = true) :
    ∀ n ∈ ns, ∀ f, t.fields.find? (·.name == n) = some f → lv.keep f.label = true := by
  unfold TableTy.labels at ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  suffices ∀ (xs : List String) (acc out : Label),
      xs.foldlM (fun l n => do return l.join (← t.lookup n).label) acc = .ok out →
      lv.keep out = true →
      lv.keep acc = true ∧ ∀ n ∈ xs, ∀ f, t.fields.find? (·.name == n) = some f → lv.keep f.label = true from
    (this ns bottom l ok kept).2
  intro xs
  induction xs with
  | nil =>
    intro acc out h k
    cases h
    exact ⟨k,by simp⟩
  | cons x xs ih =>
    intro acc out h k
    rw [List.foldlM_cons] at h
    obtain ⟨mid,step,rest⟩ := ok_bind h
    obtain ⟨kmid,tail⟩ := ih mid out rest k
    unfold TableTy.lookup at step
    cases found : t.fields.find? (·.name == x) with
    | none => simp [found] at step; cases step
    | some g =>
      simp [found] at step
      cases step
      rw [lv.keep_join_iff] at kmid
      refine ⟨kmid.1,?_⟩
      intro n mem f hf
      rcases List.mem_cons.mp mem with rfl|ht
      · rw [found] at hf; cases hf; exact kmid.2
      · exact tail n ht f hf

def projRow (lv : Level) (fs : List Field) (r : List Value) : List Value :=
  (fs.zip r).filterMap fun (f,v) => if lv.keep f.label then some v else none

def projTable (lv : Level) (t : TableTy) (a b : Rows) : Prop :=
  lv.keep t.membership = true →
    if lv.keep t.order then a.map (projRow lv t.fields) = b.map (projRow lv t.fields)
    else (a.map (projRow lv t.fields)).Perm (b.map (projRow lv t.fields))

theorem projRow_conf (L : TagSet) (t : TableTy) (r : List Value) :
    projRow (confLevel L) t.fields r = visibleRow L t r := rfl

theorem projTable_conf (L : TagSet) (t : TableTy) (a b : Rows) :
    projTable (confLevel L) t a b ↔ lowTable L t a b := Iff.rfl

theorem projRow_lookup (lv : Level) {fs : List Field} {r₁ r₂ : List Value}
    (len₁ : r₁.length = fs.length) (len₂ : r₂.length = fs.length)
    (eq : projRow lv fs r₁ = projRow lv fs r₂)
    {n : String} {f : Field} (found : fs.find? (·.name == n) = some f)
    (kept : lv.keep f.label = true) :
    ((fs.map Field.name).zip r₁).lookup n = ((fs.map Field.name).zip r₂).lookup n := by
  induction fs generalizing r₁ r₂ with
  | nil => simp at found
  | cons g gs ih =>
    cases r₁ with
    | nil => simp at len₁
    | cons v₁ vs₁ =>
      cases r₂ with
      | nil => simp at len₂
      | cons v₂ vs₂ =>
        simp only [List.length_cons,Nat.succ.injEq] at len₁ len₂
        unfold projRow at eq
        simp only [List.zip_cons_cons,List.filterMap_cons] at eq
        cases hname : (g.name == n) with
        | true =>
          simp [hname] at found
          subst f
          simp only [kept,↓reduceIte,List.cons.injEq] at eq
          have hsym : (n == g.name) = true := by
            simp at hname ⊢
            exact hname.symm
          simp [List.lookup,hsym,eq.1]
        | false =>
          simp [hname] at found
          have tailEq : projRow lv gs vs₁ = projRow lv gs vs₂ := by
            cases hkeep : lv.keep g.label <;> simp [hkeep] at eq
            · exact eq
            · exact eq.2
          have neq : (n == g.name) = false := by
            simp at hname ⊢
            exact Ne.symm hname
          simp only [List.map_cons,List.zip_cons_cons,List.lookup,neq]
          exact ih len₁ len₂ tailEq found

theorem projRow_project (lv : Level) {t : TableTy} {ns : List String} {l : Label}
    (ok : t.labels ns = .ok l) (kept : lv.keep l = true)
    {r₁ r₂ : List Value} (len₁ : r₁.length = t.fields.length) (len₂ : r₂.length = t.fields.length)
    (eq : projRow lv t.fields r₁ = projRow lv t.fields r₂) :
    project t.names ns r₁ = project t.names ns r₂ := by
  have each : ∀ n ∈ ns, (t.names.zip r₁).lookup n = (t.names.zip r₂).lookup n := by
    intro n mem
    obtain ⟨f,hf⟩ := labels_member_found ok n mem
    exact projRow_lookup lv len₁ len₂ eq hf (lv.keep_labels ok kept n mem f hf)
  clear ok kept
  unfold project
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.filterMap_cons,each n List.mem_cons_self]
    cases (t.names.zip r₂).lookup n with
    | none => exact ih (fun m hm => each m (List.mem_cons_of_mem _ hm))
    | some v => exact congrArg (v :: ·) (ih (fun m hm => each m (List.mem_cons_of_mem _ hm)))

theorem projRow_full (lv : Level) {fs : List Field} {r : List Value}
    (len : r.length = fs.length) (all : ∀ f ∈ fs, lv.keep f.label = true) :
    projRow lv fs r = r := by
  induction fs generalizing r with
  | nil => cases r <;> simp_all [projRow]
  | cons f fs ih =>
    cases r with
    | nil => simp at len
    | cons v vs =>
      simp only [projRow,List.zip_cons_cons,List.filterMap_cons,all f List.mem_cons_self,↓reduceIte]
      exact congrArg (v :: ·) (ih (by simpa using len) (fun g hg => all g (List.mem_cons_of_mem _ hg)))

theorem rowOrder_congr {names : List String} {a₁ a₂ b₁ b₂ : List Value} {os : List Order}
    (each : ∀ o ∈ os,
      (names.zip a₁).lookup o.name = (names.zip a₂).lookup o.name ∧
      (names.zip b₁).lookup o.name = (names.zip b₂).lookup o.name) :
    rowOrder names a₁ b₁ os = rowOrder names a₂ b₂ os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    obtain ⟨ha,hb⟩ := each o List.mem_cons_self
    unfold rowOrder
    rw [ha,hb]
    cases (names.zip a₂).lookup o.name <;> cases (names.zip b₂).lookup o.name <;> try rfl
    dsimp only
    split
    · exact ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    · rfl

theorem projRow_rowOrder (lv : Level) {t : TableTy} {os : List Order} {l : Label}
    (ok : t.labels (os.map Order.name) = .ok l) (kept : lv.keep l = true)
    {a₁ a₂ b₁ b₂ : List Value}
    (la₁ : a₁.length = t.fields.length) (la₂ : a₂.length = t.fields.length)
    (lb₁ : b₁.length = t.fields.length) (lb₂ : b₂.length = t.fields.length)
    (ea : projRow lv t.fields a₁ = projRow lv t.fields a₂)
    (eb : projRow lv t.fields b₁ = projRow lv t.fields b₂) :
    rowOrder t.names a₁ b₁ os = rowOrder t.names a₂ b₂ os := by
  apply rowOrder_congr
  intro o ho
  have mem : o.name ∈ os.map Order.name := List.mem_map.mpr ⟨o,ho,rfl⟩
  obtain ⟨f,hf⟩ := labels_member_found ok o.name mem
  have fk := lv.keep_labels ok kept o.name mem f hf
  exact ⟨projRow_lookup lv la₁ la₂ ea hf fk,projRow_lookup lv lb₁ lb₂ eb hf fk⟩

end DanaCore

namespace DanaCore

abbrev ExprValEvents := List (List Nat × Except Code Payload)

def exprValidations (path : List Nat) (row : List (String × Value)) (e : Expr) :
    ExprValEvents :=
  match e with
  | .e _ _ _ _ term =>
    match term with
    | .lit _ | .field _ => []
    | .if c a b =>
      match evalExpr row c with
      | .ok ⟨_,.bool true⟩ => exprValidations (path ++ [0]) row c ++ exprValidations (path ++ [1]) row a
      | .ok ⟨_,.bool false⟩ => exprValidations (path ++ [0]) row c ++ exprValidations (path ++ [2]) row b
      | _ => exprValidations (path ++ [0]) row c
    | .un op x =>
      let prior := exprValidations (path ++ [0]) row x
      if op == .validateToken then
        match evalExpr row x with
        | .error _ => prior
        | .ok v =>
          match unary .validateToken v.payload with
          | .ok (.text s) => prior ++ [(path,.ok (.text s))]
          | .error code => prior ++ [(path,.error code)]
          | _ => prior
      else if isTryParse op && !x.ty.nullable then
        match evalExpr row x with
        | .error _ => prior
        | .ok v =>
          match unary op v.payload with
          | .ok p => prior ++ [(path,.ok p)]
          | .error code => prior ++ [(path,.error code)]
      else prior
    | .bucket x _ | .round x _ => exprValidations (path ++ [0]) row x
    | .bin op x y =>
      let left := exprValidations (path ++ [0]) row x
      match evalExpr row x with
      | .error _ => left
      | .ok v =>
        if (op == .and && v.payload == .bool false) || (op == .or && v.payload == .bool true) ||
            (op == .default && v.payload != .none) then left
        else left ++ exprValidations (path ++ [1]) row y
    | .ter _ a b c =>
      let va := exprValidations (path ++ [0]) row a
      match evalExpr row a with
      | .error _ => va
      | .ok _ =>
        let vb := exprValidations (path ++ [1]) row b
        match evalExpr row b with
        | .error _ => va ++ vb
        | .ok _ => va ++ vb ++ exprValidations (path ++ [2]) row c
    | .interpolate _ parts =>
      (parts.zipIdx.attach.foldl (fun (acc : Bool × ExprValEvents) item =>
        if acc.1 then acc else
        let x := item.val.1.1
        let idx := item.val.2
        let head := exprValidations (path ++ [idx]) row x
        match evalExpr row x with
        | .error _ => (true,acc.2 ++ head)
        | .ok _ => (false,acc.2 ++ head)) (false,[])).2
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first | omega | skip
  rcases item with ⟨⟨⟨e',s'⟩,idx'⟩,hp⟩
  have hm : (e',s') ∈ parts := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
  have hlt := List.sizeOf_lt_of_mem hm
  simp at hlt ⊢; omega

theorem exprValidations_prefix (path row e) :
    ∀ pair ∈ exprValidations path row e, path <+: pair.1 := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) generalizing path with
  | h e ih =>
    obtain ⟨ty,l,f,g,term⟩ := e
    cases term with
    | lit _ | field _ => simp [exprValidations]
    | «if» c a b =>
      intro pair mem
      rw [exprValidations] at mem
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.if c a b)) := by simp; omega
      split at mem
      · rcases List.mem_append.mp mem with h|h
        · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih c hc (path ++ [0]) pair h)
        · exact List.IsPrefix.trans (List.prefix_append path [1]) (ih a ha (path ++ [1]) pair h)
      · rcases List.mem_append.mp mem with h|h
        · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih c hc (path ++ [0]) pair h)
        · exact List.IsPrefix.trans (List.prefix_append path [2]) (ih b hb (path ++ [2]) pair h)
      · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih c hc (path ++ [0]) pair mem)
    | un op x =>
      intro pair mem
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.un op x)) := by simp; omega
      rw [exprValidations] at mem
      split at mem
      · split at mem
        · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
        · split at mem
          · rcases List.mem_append.mp mem with h|h
            · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair h)
            · simp at h; rw [h]; exact List.prefix_refl _
          · rcases List.mem_append.mp mem with h|h
            · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair h)
            · simp at h; rw [h]; exact List.prefix_refl _
          · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
      · split at mem
        · split at mem
          · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
          · split at mem
            · rcases List.mem_append.mp mem with h|h
              · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair h)
              · simp at h; rw [h]; exact List.prefix_refl _
            · rcases List.mem_append.mp mem with h|h
              · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair h)
              · simp at h; rw [h]; exact List.prefix_refl _
        · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
    | bucket x w =>
      intro pair mem
      rw [exprValidations] at mem
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bucket x w)) := by simp; omega
      exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
    | round x n =>
      intro pair mem
      rw [exprValidations] at mem
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.round x n)) := by simp; omega
      exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
    | bin op x y =>
      intro pair mem
      rw [exprValidations] at mem
      have hx : sizeOf x < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      have hy : sizeOf y < sizeOf (Expr.e ty l f g (.bin op x y)) := by simp; omega
      split at mem
      · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
      · split at mem
        · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair mem)
        · rcases List.mem_append.mp mem with h|h
          · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih x hx (path ++ [0]) pair h)
          · exact List.IsPrefix.trans (List.prefix_append path [1]) (ih y hy (path ++ [1]) pair h)
    | ter op a b c =>
      intro pair mem
      rw [exprValidations] at mem
      have ha : sizeOf a < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hb : sizeOf b < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      have hc : sizeOf c < sizeOf (Expr.e ty l f g (.ter op a b c)) := by simp; omega
      dsimp only at mem
      split at mem
      · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih a ha (path ++ [0]) pair mem)
      · split at mem
        · rcases List.mem_append.mp mem with h|h
          · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih a ha (path ++ [0]) pair h)
          · exact List.IsPrefix.trans (List.prefix_append path [1]) (ih b hb (path ++ [1]) pair h)
        · rcases List.mem_append.mp mem with h|h
          · rcases List.mem_append.mp h with h1|h2
            · exact List.IsPrefix.trans (List.prefix_append path [0]) (ih a ha (path ++ [0]) pair h1)
            · exact List.IsPrefix.trans (List.prefix_append path [1]) (ih b hb (path ++ [1]) pair h2)
          · exact List.IsPrefix.trans (List.prefix_append path [2]) (ih c hc (path ++ [2]) pair h)
    | interpolate s parts =>
      intro pair mem
      rw [exprValidations] at mem
      have step : ∀ (items : List {z // z ∈ parts.zipIdx}) (init : Bool × ExprValEvents),
          (∀ q ∈ init.2, path <+: q.1) →
          ∀ q ∈ (items.foldl (fun (acc : Bool × ExprValEvents) item =>
            if acc.1 then acc else
            let x := item.val.1.1
            let idx := item.val.2
            let head := exprValidations (path ++ [idx]) row x
            match evalExpr row x with
            | .error _ => (true,acc.2 ++ head)
            | .ok _ => (false,acc.2 ++ head)) init).2, path <+: q.1 := by
        intro items
        induction items with
        | nil => intro init h; exact h
        | cons item rest ihr =>
          intro init hinit
          rw [List.foldl_cons]
          apply ihr
          intro q hq
          dsimp only at hq
          split at hq
          · exact hinit q hq
          · rcases item with ⟨⟨⟨e',s'⟩,idx'⟩,hp⟩
            have hm : (e',s') ∈ parts := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
            have hx : sizeOf e' < sizeOf (Expr.e ty l f g (.interpolate s parts)) := by
              have hlt := List.sizeOf_lt_of_mem hm
              simp at hlt ⊢; omega
            split at hq
            · rcases List.mem_append.mp hq with h1|h2
              · exact hinit q h1
              · exact List.IsPrefix.trans (List.prefix_append path [idx']) (ih e' hx _ q h2)
            · rcases List.mem_append.mp hq with h1|h2
              · exact hinit q h1
              · exact List.IsPrefix.trans (List.prefix_append path [idx']) (ih e' hx _ q h2)
      exact step parts.zipIdx.attach (false,[]) (by simp) pair mem

theorem prefix_disjoint {p : List Nat} {a b : Nat} (ne : a ≠ b) {xs : List Nat}
    (h : p ++ [b] <+: xs) : ¬(p ++ [a] <+: xs) := by
  intro ha
  obtain ⟨ta,eqa⟩ := ha
  obtain ⟨tb,eqb⟩ := h
  have eq := eqa.trans eqb.symm
  simp only [List.append_assoc,List.append_cancel_left_eq,List.cons_append,List.nil_append,List.cons.injEq] at eq
  exact ne eq.1

theorem filter_prefix_self {p : List Nat} {xs : ExprValEvents}
    (all : ∀ pair ∈ xs, p <+: pair.1) :
    xs.filter (fun pair => p.isPrefixOf pair.1) = xs :=
  List.filter_eq_self.mpr fun pair mem => List.isPrefixOf_iff_prefix.mpr (all pair mem)

theorem filter_prefix_empty {p : List Nat} {a b : Nat} (ne : a ≠ b)
    {xs : ExprValEvents}
    (all : ∀ pair ∈ xs, p ++ [b] <+: pair.1) :
    xs.filter (fun pair => (p ++ [a]).isPrefixOf pair.1) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro pair mem
  simp [List.isPrefixOf_iff_prefix,prefix_disjoint ne (all pair mem)]

theorem filter_exact_child {p : List Nat} {k : Nat}
    {xs : ExprValEvents}
    (all : ∀ pair ∈ xs, p ++ [k] <+: pair.1) :
    xs.filter (fun pair => pair.1 == p) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro pair mem
  have hlen : (p ++ [k]).length ≤ pair.1.length := (all pair mem).length_le
  simp at hlen ⊢
  intro eq
  rw [eq] at hlen
  omega

end DanaCore
