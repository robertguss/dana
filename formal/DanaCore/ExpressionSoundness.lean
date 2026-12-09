import DanaCore.ScalarSoundness

namespace DanaCore

def safeResult (P : α → Prop) : Except Code α → Prop
  | .ok v => P v
  | .error e => e = .arithmetic ∨ e = .validation

theorem safeBind {P : α → Prop} {Q : β → Prop} {x : Except Code α} {f : α → Except Code β}
    (hx : safeResult P x) (hf : ∀ a, P a → safeResult Q (f a)) : safeResult Q (x >>= f) := by
  cases x with
  | error => exact hx
  | ok a => exact hf a hx

theorem safeMap {xs : List α} {f : α → Except Code β}
    (h : ∀ a ∈ xs, safeResult (fun _ => True) (f a)) :
    safeResult (fun _ => True) (xs.mapM f) := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    rw [List.mapM_cons]
    apply safeBind (h a List.mem_cons_self)
    intro _ _
    apply safeBind (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
    exact fun _ _ => True.intro

def valueAt (t : ScalarTy) (v : Value) := v.ty = t ∧ conforms t v.payload

def bindings (fs : List Field) (row : List (String × Value)) : Prop :=
  ∀ n f, fs.find? (·.name == n) = some f → ∃ v, row.lookup n = some v ∧ valueAt f.ty v

theorem wrap {ty : ScalarTy} {x : Except Code Payload}
    (h : safeResult (conforms ty) x) :
    safeResult (valueAt ty) (x >>= fun v => pure ⟨ty,v⟩) :=
  safeBind h (fun _ hv => ⟨rfl,hv⟩)

theorem scalar_safe {t x} (h : scalarOutcome t x) : safeResult (conforms t) x := by
  cases x <;> exact h

theorem short_sound {op t u out x} (typed : binaryType op t u = some out)
    (hx : conforms t x)
    (short : (op == .and && x == .bool false || op == .or && x == .bool true ||
      op == .default && x != .none) = true) : conforms out x := by
  obtain ⟨bt,nt⟩ := t
  obtain ⟨bu,nu⟩ := u
  simp at short
  rcases short with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,ne⟩
  · cases bt <;> cases bu <;> simp [binaryType] at typed
    obtain ⟨_,rfl⟩ := typed; exact hx
  · cases bt <;> cases bu <;> simp [binaryType] at typed
    obtain ⟨_,rfl⟩ := typed; exact hx
  · cases bt <;> cases bu <;> simp [binaryType] at typed
    all_goals obtain ⟨_,rfl⟩ := typed; cases x <;> simp_all [conforms]

theorem widen {a b : ScalarTy} {x} (h : conforms a x) (base : a.base = b.base)
    (opt : a.nullable = true → b.nullable = true) : conforms b x := by
  cases x <;> simp_all [conforms]

theorem expression_sound (fs row) (bound : bindings fs row) (e : Expr)
    (valid : validExpr fs e = true) : safeResult (valueAt e.ty) (evalExpr row e) := by
  induction e using ((measure (fun x : Expr => sizeOf x)).wf.induction) with
  | h e ih =>
    cases e with
    | e ty l f g term =>
      rw [validExpr.eq_def] at valid
      rw [evalExpr.eq_def]
      apply wrap
      cases term <;> simp only [Bool.and_eq_true,beq_iff_eq,termType] at valid
      all_goals simp only [Expr.ty]
      all_goals obtain ⟨⟨typed,ann⟩,children⟩ := valid
      all_goals clear ann
      case lit v =>
        cases typed
        exact (of_decide_eq_true children : conforms v.ty v.payload)
      case field n =>
        cases found : fs.find? (·.name == n) with
        | none => simp [found] at typed
        | some field =>
          simp [found] at typed
          obtain ⟨v,hv,_,hv'⟩ := bound n field found
          rw [hv]
          subst ty
          exact hv'
      case un op x =>
        apply safeBind (ih x (by change sizeOf x < _; simp; omega) children)
        exact fun _ h => scalar_safe (unary_sound typed h.2)
      case bin op x y =>
        apply safeBind (ih x (by change sizeOf x < _; simp; omega) children.1)
        intro v hv
        split
        · exact short_sound typed hv.2 (by assumption)
        · apply safeBind (ih y (by change sizeOf y < _; simp; omega) children.2)
          exact fun _ h => scalar_safe (binary_sound typed hv.2 h.2)
      case ter op a b c =>
        apply safeBind (ih a (by change sizeOf a < _; simp; omega) children.1.1)
        intro va hva
        apply safeBind (ih b (by change sizeOf b < _; simp; omega) children.1.2)
        intro vb hvb
        apply safeBind (ih c (by change sizeOf c < _; simp; omega) children.2)
        exact fun _ hvc => scalar_safe (ternary_sound typed hva.2 hvb.2 hvc.2)
      case «if» c a b =>
        simp at typed
        obtain ⟨⟨ct,eq⟩,rfl⟩ := typed
        apply safeBind (ih c (by change sizeOf c < _; simp; omega) children.1.1)
        rintro ⟨_,v⟩ ⟨_,hv⟩
        rw [ct] at hv
        cases v <;> simp [conforms] at hv
        rename_i flag hvTrue
        cases flag <;> simp only
        · apply safeBind (ih b (by change sizeOf b < _; simp; omega) children.2)
          exact fun _ h => widen (b := ⟨a.ty.base,a.ty.nullable || b.ty.nullable⟩) h.2 eq.symm (by simp_all)
        · apply safeBind (ih a (by change sizeOf a < _; simp; omega) children.1.2)
          exact fun _ h => widen (b := ⟨a.ty.base,a.ty.nullable || b.ty.nullable⟩) h.2 rfl (by simp_all)
      case bucket x w =>
        simp at typed
        obtain ⟨⟨base,pos⟩,rfl⟩ := typed
        apply safeBind (ih x (by change sizeOf x < _; simp; omega) children)
        rintro ⟨_,v⟩ ⟨_,hv⟩
        cases v <;> simp [conforms,base] at hv
        · exact hv
        · simp [Nat.ne_of_gt pos]
          rw [show x.ty = ⟨.int,x.ty.nullable⟩ from by rw [← base]]
          exact scalar_safe (int_sound _ _)
      case round x n =>
        simp at typed
        obtain ⟨⟨base,_⟩,rfl⟩ := typed
        apply safeBind (ih x (by change sizeOf x < _; simp; omega) children)
        rintro ⟨_,v⟩ ⟨_,hv⟩
        cases v <;> simp [conforms,base] at hv
        · exact hv
        · rw [show x.ty = ⟨.decimal,x.ty.nullable⟩ from by rw [← base]]
          exact scalar_safe (decimal_sound _ _)
      case interpolate s parts =>
        cases typed
        apply safeBind (safeMap ?_)
        · exact fun _ _ => rfl
        intro pair mem
        apply safeBind (ih pair.val.1 ?_ (List.all_eq_true.mp children pair mem))
        · exact fun _ _ => True.intro
        · change sizeOf pair.val.1 < _
          have h := List.sizeOf_lt_of_mem pair.property
          cases pair with
          | mk p _ => cases p; simp_all; omega

end DanaCore
