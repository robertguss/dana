import DanaCore.ExprNI
import DanaCore.ExprNITrust

namespace DanaCore

theorem projRow_append (lv : Level) {fs₁ fs₂ : List Field} {r₁ r₂ : List Value}
    (h₁ : r₁.length = fs₁.length) :
    projRow lv (fs₁ ++ fs₂) (r₁ ++ r₂) = projRow lv fs₁ r₁ ++ projRow lv fs₂ r₂ := by
  unfold projRow
  rw [List.zip_append (show fs₁.length = r₁.length from h₁.symm),List.filterMap_append]

theorem projRow_empty_all (lv : Level) {fs : List Field} {r : List Value}
    (hnone : ∀ f ∈ fs, lv.keep f.label = false) :
    projRow lv fs r = [] := by
  induction fs generalizing r with
  | nil => simp [projRow]
  | cons f fs ih =>
    cases r with
    | nil => simp [projRow]
    | cons v vs =>
      simp only [projRow,List.zip_cons_cons,List.filterMap_cons,hnone f List.mem_cons_self,
        Bool.false_eq_true,↓reduceIte]
      exact ih (fun x hx => hnone x (List.mem_cons_of_mem _ hx))

theorem projRow_congr_labels (lv : Level) {fs₁ fs₂ : List Field} {r : List Value}
    (hl : fs₁.length = fs₂.length)
    (heq : ∀ pair ∈ fs₁.zip fs₂, lv.keep pair.1.label = lv.keep pair.2.label) :
    projRow lv fs₁ r = projRow lv fs₂ r := by
  induction fs₁ generalizing fs₂ r with
  | nil => cases fs₂ <;> simp [projRow] at hl ⊢
  | cons f₁ fs₁ ih =>
    cases fs₂ with
    | nil => simp at hl
    | cons f₂ fs₂ =>
      cases r with
      | nil => simp [projRow]
      | cons v vs =>
        simp only [projRow,List.zip_cons_cons,List.filterMap_cons]
        have h1 := heq (f₁,f₂) List.mem_cons_self
        rw [h1]
        have iht := ih (by simpa using hl) (fun p hp => heq p (List.mem_cons_of_mem _ hp)) (r := vs)
        cases lv.keep f₂.label <;> simp [projRow] at iht ⊢ <;> exact iht

theorem projRow_weaken (lv : Level) {fs₁ fs₂ : List Field} {r₁ r₂ : List Value}
    (hl : fs₁.length = fs₂.length) (lr₁ : r₁.length = fs₁.length) (lr₂ : r₂.length = fs₁.length)
    (hweaken : ∀ pair ∈ fs₁.zip fs₂, lv.keep pair.2.label = true → lv.keep pair.1.label = true)
    (eq : projRow lv fs₁ r₁ = projRow lv fs₁ r₂) :
    projRow lv fs₂ r₁ = projRow lv fs₂ r₂ := by
  induction fs₁ generalizing fs₂ r₁ r₂ with
  | nil => cases fs₂ <;> simp [projRow] at hl ⊢
  | cons f₁ fs₁ ih =>
    cases fs₂ with
    | nil => simp at hl
    | cons f₂ fs₂ =>
      cases r₁ with
      | nil => simp at lr₁
      | cons v₁ vs₁ =>
        cases r₂ with
        | nil => simp at lr₂
        | cons v₂ vs₂ =>
          simp only [projRow,List.zip_cons_cons,List.filterMap_cons] at eq ⊢
          have tailEq : projRow lv fs₁ vs₁ = projRow lv fs₁ vs₂ := by
            cases hk₁ : lv.keep f₁.label <;> simp [hk₁] at eq
            · exact eq
            · exact eq.2
          have iht := ih (by simpa using hl) (by simpa using lr₁) (by simpa using lr₂)
            (fun p hp => hweaken p (List.mem_cons_of_mem _ hp)) tailEq
          cases hk₂ : lv.keep f₂.label with
          | false => simpa [projRow] using iht
          | true =>
            have hk₁ := hweaken (f₁,f₂) List.mem_cons_self hk₂
            simp [hk₁] at eq
            simpa [projRow,eq.1] using iht

theorem filter_map_eq {α β : Type} {xs ys : List α} (f : α → β) (p q : α → Bool)
    (hmap : xs.map f = ys.map f)
    (hag : ∀ x ∈ xs, ∀ y ∈ ys, f x = f y → p x = q y) :
    (xs.filter p).map f = (ys.filter q).map f := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hmap ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hmap
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at hmap
      have hpq := hag x List.mem_cons_self y List.mem_cons_self hmap.1
      have ihr := ih hmap.2 fun a ha b hb eq =>
        hag a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) eq
      simp only [List.filter_cons,hpq]
      cases q y <;> simp [hmap.1,ihr]

theorem merge_map_eq {α β : Type} (f : α → β) (le₁ le₂ : α → α → Bool)
    {xs₁ ys₁ xs₂ ys₂ : List α}
    (hx : xs₁.map f = xs₂.map f) (hy : ys₁.map f = ys₂.map f)
    (hag : ∀ a ∈ xs₁, ∀ b ∈ ys₁, ∀ a' ∈ xs₂, ∀ b' ∈ ys₂,
      f a = f a' → f b = f b' → le₁ a b = le₂ a' b') :
    (List.merge xs₁ ys₁ le₁).map f = (List.merge xs₂ ys₂ le₂).map f := by
  induction xs₁ generalizing xs₂ ys₁ ys₂ with
  | nil =>
    cases xs₂ with
    | nil => simpa [List.merge] using hy
    | cons _ _ => simp at hx
  | cons a xs₁ ihx =>
    cases xs₂ with
    | nil => simp at hx
    | cons a' xs₂ =>
      simp only [List.map_cons,List.cons.injEq] at hx
      induction ys₁ generalizing ys₂ with
      | nil =>
        cases ys₂ with
        | nil => simp [hx.1,hx.2]
        | cons _ _ => simp at hy
      | cons b ys₁ ihy =>
        cases ys₂ with
        | nil => simp at hy
        | cons b' ys₂ =>
          simp only [List.map_cons,List.cons.injEq] at hy
          have hle := hag a List.mem_cons_self b List.mem_cons_self a' List.mem_cons_self b' List.mem_cons_self hx.1 hy.1
          simp only [List.merge,hle]
          cases le₂ a' b' with
          | true =>
            simp only [↓reduceIte,List.map_cons,hx.1,List.cons.injEq,true_and]
            exact ihx hx.2 (by simp [hy.1,hy.2]) fun u hu v hv u' hu' v' hv' eu ev =>
              hag u (List.mem_cons_of_mem _ hu) v hv u' (List.mem_cons_of_mem _ hu') v' hv' eu ev
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,hy.1,List.cons.injEq,true_and]
            exact ihy hy.2 fun u hu v hv u' hu' v' hv' eu ev =>
              hag u hu v (List.mem_cons_of_mem _ hv) u' hu' v' (List.mem_cons_of_mem _ hv') eu ev

theorem mergeSort_map_eq {α β : Type} (f : α → β) (le₁ le₂ : α → α → Bool) :
    ∀ (xs ys : List α), xs.map f = ys.map f →
    (∀ a ∈ xs, ∀ b ∈ xs, ∀ a' ∈ ys, ∀ b' ∈ ys,
      f a = f a' → f b = f b' → le₁ a b = le₂ a' b') →
    (xs.mergeSort le₁).map f = (ys.mergeSort le₂).map f := by
  intro xs
  induction xs using ((measure (fun l : List α => l.length)).wf.induction) with
  | h xs ih =>
    intro ys hmap hag
    match xs,ys with
    | [],[] => simp
    | [a],[a'] => simpa using hmap
    | a::b::xs,a'::b'::ys =>
      rw [List.mergeSort.eq_3,List.mergeSort.eq_3]
      simp only [List.MergeSort.Internal.splitInTwo]
      have hlen : (a :: b :: xs).length = (a' :: b' :: ys).length := by
        have := congrArg List.length hmap; simpa using this
      let k := ((a :: b :: xs).length + 1) / 2
      have hk : ((a' :: b' :: ys).length + 1) / 2 = k := by simp [k,← hlen]
      have hl₁ : ((a :: b :: xs).take k).length < (a :: b :: xs).length := by simp [k]; omega
      have hl₂ : ((a :: b :: xs).drop k).length < (a :: b :: xs).length := by simp [k]; omega
      have htmap : ((a :: b :: xs).take k).map f = ((a' :: b' :: ys).take k).map f := by
        rw [List.map_take,List.map_take,hmap]
      have hdmap : ((a :: b :: xs).drop k).map f = ((a' :: b' :: ys).drop k).map f := by
        rw [List.map_drop,List.map_drop,hmap]
      have ih₁ := ih _ hl₁ _ htmap fun u hu v hv u' hu' v' hv' eu ev =>
        hag u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv)
          u' (List.mem_of_mem_take hu') v' (List.mem_of_mem_take hv') eu ev
      have ih₂ := ih _ hl₂ _ hdmap fun u hu v hv u' hu' v' hv' eu ev =>
        hag u (List.mem_of_mem_drop hu) v (List.mem_of_mem_drop hv)
          u' (List.mem_of_mem_drop hu') v' (List.mem_of_mem_drop hv') eu ev
      rw [hk]
      simp only [List.splitAt_eq]
      apply merge_map_eq f le₁ le₂ ih₁ ih₂
      intro u hu v hv u' hu' v' hv' eu ev
      have hu1 : u ∈ a :: b :: xs := List.mem_of_mem_take ((List.mergeSort_perm _ _).subset hu)
      have hv1 : v ∈ a :: b :: xs := List.mem_of_mem_drop ((List.mergeSort_perm _ _).subset hv)
      have hu2 : u' ∈ a' :: b' :: ys := List.mem_of_mem_take ((List.mergeSort_perm _ _).subset hu')
      have hv2 : v' ∈ a' :: b' :: ys := List.mem_of_mem_drop ((List.mergeSort_perm _ _).subset hv')
      exact hag u hu1 v hv1 u' hu2 v' hv2 eu ev
    | [],_::_ | _::_,[] | [_],_::_::_ | _::_::_,[_] =>
      have := congrArg List.length hmap; simp at this

theorem firstPer_map_eq {α β : Type} (f : α → β) (k₁ k₂ : α → List Value) :
    ∀ (xs ys : List α), xs.map f = ys.map f →
    (∀ x ∈ xs, ∀ y ∈ ys, f x = f y → k₁ x = k₂ y) →
    (firstPer k₁ xs).map f = (firstPer k₂ ys).map f := by
  intro xs
  induction xs using ((measure (fun l : List α => l.length)).wf.induction) with
  | h xs ih =>
    intro ys hmap hag
    cases xs with
    | nil => cases ys <;> simp [firstPer] at hmap ⊢
    | cons x rest =>
      cases ys with
      | nil => simp at hmap
      | cons y rest' =>
        simp only [List.map_cons,List.cons.injEq] at hmap
        rw [firstPer.eq_def,firstPer.eq_def]
        simp only [List.map_cons,hmap.1,List.cons.injEq,true_and]
        have hkx : k₁ x = k₂ y := hag x List.mem_cons_self y List.mem_cons_self hmap.1
        have hflt : (rest.filter fun z => k₁ z != k₁ x).map f =
            (rest'.filter fun z => k₂ z != k₂ y).map f := by
          apply filter_map_eq f _ _ hmap.2
          intro a ha b hb eq
          rw [hag a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) eq,hkx]
        exact ih _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) _ hflt fun a ha b hb eq =>
          hag a (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1)
            b (List.mem_cons_of_mem _ (List.mem_filter.mp hb).1) eq

theorem filter_perm_of_agree {α β γ : Type} {xs : List α} {ys : List β}
    (f : α → γ) (g : β → γ) (p : α → Bool) (q : β → Bool)
    (hp : (xs.map f).Perm (ys.map g))
    (hag : ∀ x ∈ xs, ∀ y ∈ ys, f x = g y → p x = q y) :
    ((xs.filter p).map f).Perm ((ys.filter q).map g) := by
  induction xs generalizing ys with
  | nil =>
    simp at hp
    have hys : ys = [] := by cases ys <;> simp at hp ⊢
    subst hys; simp
  | cons x xs ih =>
    have hmem : f x ∈ ys.map g := hp.subset List.mem_cons_self
    obtain ⟨y,hy,hfg⟩ := List.mem_map.mp hmem
    obtain ⟨ys₁,ys₂,rfl⟩ := List.append_of_mem hy
    have hpeq : p x = q y := hag x List.mem_cons_self y (by simp) hfg.symm
    have hrest : (xs.map f).Perm ((ys₁ ++ ys₂).map g) := by
      have hp' : (f x :: xs.map f).Perm (g y :: (ys₁ ++ ys₂).map g) := by
        refine hp.trans ?_
        simp only [List.map_append,List.map_cons]
        exact List.perm_middle
      rw [hfg] at hp'
      exact List.Perm.cons_inv hp'
    have ihr := ih hrest fun a ha b hb eq =>
      hag a (List.mem_cons_of_mem _ ha) b (by simp at hb ⊢; grind) eq
    simp only [List.filter_cons,List.filter_append,List.map_append]
    cases hpv : p x with
    | false =>
      have hqv : q y = false := hpeq.symm.trans hpv
      simp only [hqv,Bool.false_eq_true,↓reduceIte,List.filter_append,List.map_append] at ihr ⊢
      exact ihr
    | true =>
      have hqv : q y = true := hpeq.symm.trans hpv
      simp only [hqv,↓reduceIte,List.map_cons,List.filter_append,List.map_append] at ihr ⊢
      rw [← hfg]
      exact (List.Perm.cons (g y) ihr).trans List.perm_middle.symm

theorem map_perm_of_agree {α β γ δ : Type} {xs : List α} {ys : List β}
    (f : α → γ) (g : β → γ) (f' : α → δ) (g' : β → δ)
    (hp : (xs.map f).Perm (ys.map g))
    (hag : ∀ x ∈ xs, ∀ y ∈ ys, f x = g y → f' x = g' y) :
    (xs.map f').Perm (ys.map g') := by
  induction xs generalizing ys with
  | nil =>
    simp at hp
    have hys : ys = [] := by cases ys <;> simp at hp ⊢
    subst hys; simp
  | cons x xs ih =>
    have hmem : f x ∈ ys.map g := hp.subset List.mem_cons_self
    obtain ⟨y,hy,hfg⟩ := List.mem_map.mp hmem
    obtain ⟨ys₁,ys₂,rfl⟩ := List.append_of_mem hy
    have heq' : f' x = g' y := hag x List.mem_cons_self y (by simp) hfg.symm
    have hrest : (xs.map f).Perm ((ys₁ ++ ys₂).map g) := by
      have hp' : (f x :: xs.map f).Perm (g y :: (ys₁ ++ ys₂).map g) := by
        refine hp.trans ?_
        simp only [List.map_append,List.map_cons]
        exact List.perm_middle
      rw [hfg] at hp'
      exact List.Perm.cons_inv hp'
    have ihr := ih hrest fun a ha b hb eq =>
      hag a (List.mem_cons_of_mem _ ha) b (by simp at hb ⊢; grind) eq
    simp only [List.map_cons,List.map_append,heq'] at ihr ⊢
    exact (List.Perm.cons (g' y) ihr).trans List.perm_middle.symm

theorem lookup_some_of_mem {fs : List Field} {r : List Value} (hl : r.length = fs.length)
    {n : String} (hm : n ∈ fs.map Field.name) :
    ∃ v, ((fs.map Field.name).zip r).lookup n = some v := by
  induction fs generalizing r with
  | nil => cases hm
  | cons f fs ih =>
    cases r with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.map_cons,List.zip_cons_cons,List.lookup_cons]
      cases heq : (n == f.name) with
      | true => exact ⟨v,rfl⟩
      | false =>
        simp only [List.map_cons,List.mem_cons] at hm
        rcases hm with rfl|ht
        · simp at heq
        · exact ih (by simpa using hl) ht

theorem lookup_find_nodup {fs : List Field} (hn : (fs.map Field.name).Nodup) {f : Field} (hm : f ∈ fs) :
    fs.find? (·.name == f.name) = some f := by
  induction fs with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons,List.nodup_cons] at hn
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl|ht
    · simp
    · have hne : (hd.name == f.name) = false := by
        rw [beq_eq_false_iff_ne]
        intro eq; exact hn.1 (eq ▸ List.mem_map.mpr ⟨f,ht,rfl⟩)
      simp only [hne]
      exact ih hn.2 ht

theorem projRow_project_fields (lv : Level) {fs out : List Field}
    (hsub : ∀ f ∈ out, fs.find? (·.name == f.name) = some f)
    {r₁ r₂ : List Value} (hl₁ : r₁.length = fs.length) (hl₂ : r₂.length = fs.length)
    (eq : projRow lv fs r₁ = projRow lv fs r₂) :
    projRow lv out (project (fs.map Field.name) (out.map Field.name) r₁) =
      projRow lv out (project (fs.map Field.name) (out.map Field.name) r₂) := by
  induction out with
  | nil => simp [projRow,project]
  | cons f rest ih =>
    have hf := hsub f List.mem_cons_self
    have hmem : f.name ∈ fs.map Field.name := List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some hf,rfl⟩
    obtain ⟨v₁,h₁⟩ := lookup_some_of_mem hl₁ hmem
    obtain ⟨v₂,h₂⟩ := lookup_some_of_mem hl₂ hmem
    have iht := ih (fun g hg => hsub g (List.mem_cons_of_mem _ hg))
    simp only [project,List.map_cons,List.filterMap_cons,h₁,h₂,projRow,List.zip_cons_cons] at iht ⊢
    cases hk : lv.keep f.label with
    | false => simpa [hk,projRow] using iht
    | true =>
      have lk := projRow_lookup lv hl₁ hl₂ eq hf hk
      rw [h₁,h₂] at lk; cases lk
      simpa [hk,projRow] using iht

theorem projTable_select_drop (lv : Level) {t out : TableTy} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hm : out.membership = t.membership) (ho : out.order = t.order)
    (hsub : ∀ f ∈ out.fields, t.fields.find? (·.name == f.name) = some f)
    (prev : projTable lv t a b) :
    projTable lv out (a.map (project t.names out.names)) (b.map (project t.names out.names)) := by
  unfold projTable at prev ⊢
  rw [hm,ho]
  intro hmem
  have prev := prev hmem
  split
  · rename_i hord; simp only [hord,↓reduceIte] at prev
    simp only [List.map_map]
    have aux : ∀ xs ys : Rows,
        (∀ r ∈ xs, r.length = t.fields.length) → (∀ r ∈ ys, r.length = t.fields.length) →
        xs.map (projRow lv t.fields) = ys.map (projRow lv t.fields) →
        xs.map (fun r => projRow lv out.fields (project t.names out.names r)) =
          ys.map (fun r => projRow lv out.fields (project t.names out.names r)) := by
      intro xs
      induction xs with
      | nil => intro ys _ _ heq; cases ys <;> simp at heq ⊢
      | cons x xs ih =>
        intro ys hx hy heq
        cases ys with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.map_cons,List.cons.injEq] at heq ⊢
          exact ⟨projRow_project_fields lv hsub (hx x List.mem_cons_self) (hy y List.mem_cons_self) heq.1,
            ih ys (fun r hr => hx r (List.mem_cons_of_mem _ hr)) (fun r hr => hy r (List.mem_cons_of_mem _ hr)) heq.2⟩
    exact aux a b (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) prev
  · rename_i hnord; simp only [hnord] at prev
    simp only [List.map_map]
    exact map_perm_of_agree (projRow lv t.fields) (projRow lv t.fields)
      (fun r => projRow lv out.fields (project t.names out.names r))
      (fun r => projRow lv out.fields (project t.names out.names r))
      prev fun x hx y hy eq => projRow_project_fields lv hsub (ht₁.2 x hx).1 (ht₂.2 y hy).1 eq

theorem projTable_rename (lv : Level) {t out : TableTy} {a b : Rows}
    (hm : out.membership = t.membership) (ho : out.order = t.order)
    (hl : out.fields.length = t.fields.length)
    (hlab : ∀ pair ∈ out.fields.zip t.fields, lv.keep pair.1.label = lv.keep pair.2.label)
    (prev : projTable lv t a b) :
    projTable lv out a b := by
  have heq : projRow lv out.fields = projRow lv t.fields := funext fun r =>
    projRow_congr_labels lv hl hlab
  unfold projTable at prev ⊢
  rw [hm,ho,heq]
  exact prev

theorem projTable_redact (lv : Level) {t out : TableTy} {ns : List String} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hm : out.membership = t.membership) (ho : out.order = t.order)
    (hl : out.fields.length = t.fields.length)
    (hlab : ∀ k (hk : k < t.fields.length),
      lv.keep (out.fields[k]'(by omega)).label =
        if ns.contains (t.fields[k]'hk).name then true else lv.keep (t.fields[k]'hk).label)
    (prev : projTable lv t a b) :
    projTable lv out
      (a.map fun r => (t.names.zip r).map fun (n,v) => if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v)
      (b.map fun r => (t.names.zip r).map fun (n,v) => if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v) := by
  have hrow : ∀ (fs₁ fs₂ : List Field) (xs ys : List Value)
      (h1 : fs₁.length = fs₂.length), xs.length = fs₂.length → ys.length = fs₂.length →
      (∀ k (hk : k < fs₂.length), lv.keep (fs₁[k]'(by omega)).label =
        if ns.contains (fs₂[k]'hk).name then true else lv.keep (fs₂[k]'hk).label) →
      projRow lv fs₂ xs = projRow lv fs₂ ys →
      projRow lv fs₁ (((fs₂.map Field.name).zip xs).map fun (n,v) => if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v) =
      projRow lv fs₁ (((fs₂.map Field.name).zip ys).map fun (n,v) => if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v) := by
    intro fs₁
    induction fs₁ with
    | nil => intro fs₂ xs ys h1 _ _ _ _; cases fs₂ <;> simp [projRow] at h1 ⊢
    | cons g₁ gs₁ ih =>
      intro fs₂ xs ys h1 h2 h3 hlk heq
      cases fs₂ with
      | nil => simp at h1
      | cons g₂ gs₂ =>
        cases xs with
        | nil => simp at h2
        | cons x xs =>
          cases ys with
          | nil => simp at h3
          | cons y ys =>
            simp only [projRow,List.map_cons,List.zip_cons_cons,List.filterMap_cons] at heq ⊢
            have h0 := hlk 0 (Nat.zero_lt_succ _)
            simp only [List.getElem_cons_zero] at h0
            have tailEq : projRow lv gs₂ xs = projRow lv gs₂ ys := by
              cases hk₂ : lv.keep g₂.label <;> simp [hk₂] at heq
              · exact heq
              · exact heq.2
            have iht := ih gs₂ xs ys (by simpa using h1) (by simpa using h2) (by simpa using h3)
              (fun k hk => by simpa using hlk (k + 1) (Nat.succ_lt_succ hk)) tailEq
            unfold projRow at iht
            cases hc : ns.contains g₂.name with
            | true =>
              simp only [hc,↓reduceIte] at h0 ⊢
              simp only [h0,↓reduceIte,List.cons.injEq,true_and]
              exact iht
            | false =>
              simp only [hc,Bool.false_eq_true,↓reduceIte] at h0 ⊢
              rw [h0]
              cases hk₂ : lv.keep g₂.label <;> simp only [hk₂,Bool.false_eq_true,↓reduceIte] at heq ⊢
              · exact iht
              · simp only [List.cons.injEq] at heq ⊢; exact ⟨heq.1,iht⟩
  unfold projTable at prev ⊢
  rw [hm,ho]
  intro hmem
  have prev := prev hmem
  split
  · rename_i hord; simp only [hord,↓reduceIte] at prev
    simp only [List.map_map]
    have aux : ∀ xs ys : Rows,
        (∀ r ∈ xs, r.length = t.fields.length) → (∀ r ∈ ys, r.length = t.fields.length) →
        xs.map (projRow lv t.fields) = ys.map (projRow lv t.fields) →
        xs.map (fun r => projRow lv out.fields ((t.names.zip r).map fun (n,v) => if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v)) =
        ys.map (fun r => projRow lv out.fields ((t.names.zip r).map fun (n,v) => if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v)) := by
      intro xs
      induction xs with
      | nil => intro ys _ _ heq; cases ys <;> simp at heq ⊢
      | cons x xs ih =>
        intro ys hx hy heq
        cases ys with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.map_cons,List.cons.injEq] at heq ⊢
          exact ⟨hrow out.fields t.fields x y hl (hx x List.mem_cons_self) (hy y List.mem_cons_self) hlab heq.1,
            ih ys (fun r hr => hx r (List.mem_cons_of_mem _ hr)) (fun r hr => hy r (List.mem_cons_of_mem _ hr)) heq.2⟩
    exact aux a b (fun r hr => (ht₁.2 r hr).1) (fun r hr => (ht₂.2 r hr).1) prev
  · rename_i hnord; simp only [hnord] at prev
    simp only [List.map_map]
    exact map_perm_of_agree (projRow lv t.fields) (projRow lv t.fields) _ _ prev
      fun x hx y hy eq => hrow out.fields t.fields x y hl (ht₁.2 x hx).1 (ht₂.2 y hy).1 hlab eq

theorem projTable_limit (lv : Level) {t out : TableTy} {n : Nat} {a b : Rows}
    (hm : out.membership = t.axes) (ho : out.order = t.axes) (hf : out.fields = t.fields)
    (prev : projTable lv t a b) :
    projTable lv out (a.take n) (b.take n) := by
  unfold projTable at prev ⊢
  rw [hm,ho,hf]
  intro hax
  simp only [hax,↓reduceIte]
  simp only [TableTy.axes,lv.keep_join_iff] at hax
  have prev := prev hax.1
  simp only [hax.2,↓reduceIte] at prev
  rw [List.map_take,List.map_take,prev]

theorem projTable_sort (lv : Level) {t out : TableTy} {os : List Order} {ol : Label} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hm : out.membership = t.membership) (ho : out.order = t.axes.join ol)
    (hf : out.fields = t.fields) (hok : t.labels (os.map Order.name) = .ok ol)
    (prev : projTable lv t a b) :
    projTable lv out
      (a.mergeSort fun x y => rowOrder t.names x y os != .gt)
      (b.mergeSort fun x y => rowOrder t.names x y os != .gt) := by
  unfold projTable at prev ⊢
  rw [hm,ho,hf]
  intro hmem
  have prev := prev hmem
  split
  · rename_i hord
    simp only [TableTy.axes,lv.keep_join_iff] at hord
    simp only [hord.1.2,↓reduceIte] at prev
    exact mergeSort_map_eq (projRow lv t.fields) _ _ a b prev fun u hu v hv u' hu' v' hv' eu ev => by
      rw [projRow_rowOrder lv hok hord.2 (ht₁.2 u hu).1 (ht₂.2 u' hu').1 (ht₁.2 v hv).1 (ht₂.2 v' hv').1 eu ev]
  · have hp₁ := (List.mergeSort_perm a (fun x y => rowOrder t.names x y os != .gt)).map (projRow lv t.fields)
    have hp₂ := (List.mergeSort_perm b (fun x y => rowOrder t.names x y os != .gt)).map (projRow lv t.fields)
    split at prev
    · exact hp₁.trans (prev ▸ hp₂.symm)
    · exact hp₁.trans (prev.trans hp₂.symm)

theorem projTable_dedupe (lv : Level) {t out : TableTy} {ns : List String} {kl : Label} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hm : out.membership = t.axes.join kl) (ho : out.order = t.axes.join kl)
    (hl : out.fields.length = t.fields.length)
    (hlab : ∀ pair ∈ out.fields.zip t.fields, lv.keep pair.1.label = lv.keep pair.2.label)
    (hok : t.labels ns = .ok kl)
    (prev : projTable lv t a b) :
    projTable lv out (firstPer (project t.names ns) a) (firstPer (project t.names ns) b) := by
  have heq : projRow lv out.fields = projRow lv t.fields := funext fun r =>
    projRow_congr_labels lv hl hlab
  unfold projTable at prev ⊢
  rw [hm,ho,heq]
  intro hax
  simp only [hax,↓reduceIte]
  simp only [TableTy.axes,lv.keep_join_iff] at hax
  have prev := prev hax.1.1
  simp only [hax.1.2,↓reduceIte] at prev
  exact firstPer_map_eq (projRow lv t.fields) (project t.names ns) (project t.names ns) a b prev
    fun x hx y hy eq => projRow_project lv hok hax.2 (ht₁.2 x hx).1 (ht₂.2 y hy).1 eq

theorem projTable_distinct (lv : Level) {t out : TableTy} {kl : Label} {a b : Rows}
    (ht₁ : typedBag t a) (ht₂ : typedBag t b)
    (hm : out.membership = t.axes.join kl) (ho : out.order = t.axes.join kl)
    (hf : out.fields = t.fields) (hok : t.labels t.names = .ok kl)
    (prev : projTable lv t a b) :
    projTable lv out (firstPer id a) (firstPer id b) := by
  unfold projTable at prev ⊢
  rw [hm,ho,hf]
  intro hax
  simp only [hax,↓reduceIte]
  simp only [TableTy.axes,lv.keep_join_iff] at hax
  have prev := prev hax.1.1
  simp only [hax.1.2,↓reduceIte] at prev
  have hall : ∀ f ∈ t.fields, lv.keep f.label = true := by
    intro f hf'
    have hmem : f.name ∈ t.names := List.mem_map.mpr ⟨f,hf',rfl⟩
    obtain ⟨g,hg⟩ := labels_member_found hok f.name hmem
    have hfg := lookup_find_nodup ht₁.1 hf'
    rw [hfg] at hg; cases hg
    exact lv.keep_labels hok hax.2 f.name hmem f hfg
  exact firstPer_map_eq (projRow lv t.fields) id id a b prev fun x hx y hy eq => by
    rw [projRow_full lv (ht₁.2 x hx).1 hall,projRow_full lv (ht₂.2 y hy).1 hall] at eq; exact eq

theorem projTable_union (lv : Level) {x y out : TableTy} {a₁ a₂ b₁ b₂ : Rows}
    (hx₁ : typedBag x a₁) (hx₂ : typedBag x a₂) (hy₁ : typedBag y b₁) (hy₂ : typedBag y b₂)
    (hm : out.membership = x.membership.join y.membership)
    (ho : out.order = x.axes.join y.axes)
    (hl₁ : x.fields.length = out.fields.length) (hl₂ : y.fields.length = out.fields.length)
    (hw₁ : ∀ pair ∈ x.fields.zip out.fields, lv.keep pair.2.label = true → lv.keep pair.1.label = true)
    (hw₂ : ∀ pair ∈ y.fields.zip out.fields, lv.keep pair.2.label = true → lv.keep pair.1.label = true)
    (px : projTable lv x a₁ a₂) (py : projTable lv y b₁ b₂) :
    projTable lv out (a₁ ++ b₁) (a₂ ++ b₂) := by
  have wmap : ∀ (t : TableTy) (hl : t.fields.length = out.fields.length)
      (hw : ∀ pair ∈ t.fields.zip out.fields, lv.keep pair.2.label = true → lv.keep pair.1.label = true)
      (xs ys : Rows), (∀ r ∈ xs, r.length = t.fields.length) → (∀ r ∈ ys, r.length = t.fields.length) →
      (xs.map (projRow lv t.fields) = ys.map (projRow lv t.fields) →
        xs.map (projRow lv out.fields) = ys.map (projRow lv out.fields)) ∧
      ((xs.map (projRow lv t.fields)).Perm (ys.map (projRow lv t.fields)) →
        (xs.map (projRow lv out.fields)).Perm (ys.map (projRow lv out.fields))) := by
    intro t hl hw xs ys hxs hys
    refine ⟨?_,fun hp => map_perm_of_agree (projRow lv t.fields) (projRow lv t.fields)
      (projRow lv out.fields) (projRow lv out.fields) hp fun r₁ hr₁ r₂ hr₂ eq =>
        projRow_weaken lv hl (hxs r₁ hr₁) (hys r₂ hr₂) hw eq⟩
    intro heq
    induction xs generalizing ys with
    | nil => cases ys <;> simp at heq ⊢
    | cons u us ih =>
      cases ys with
      | nil => simp at heq
      | cons v vs =>
        simp only [List.map_cons,List.cons.injEq] at heq ⊢
        exact ⟨projRow_weaken lv hl (hxs u List.mem_cons_self) (hys v List.mem_cons_self) hw heq.1,
          ih vs (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) (fun r hr => hys r (List.mem_cons_of_mem _ hr)) heq.2⟩
  unfold projTable at px py ⊢
  rw [hm,ho]
  intro hmem
  simp only [lv.keep_join_iff] at hmem
  have px := px hmem.1
  have py := py hmem.2
  split
  · rename_i hord
    simp only [TableTy.axes,lv.keep_join_iff] at hord
    simp only [hord.1.2,hord.2.2,↓reduceIte] at px py
    simp only [List.map_append]
    rw [(wmap x hl₁ hw₁ a₁ a₂ (fun r hr => (hx₁.2 r hr).1) (fun r hr => (hx₂.2 r hr).1)).1 px,
      (wmap y hl₂ hw₂ b₁ b₂ (fun r hr => (hy₁.2 r hr).1) (fun r hr => (hy₂.2 r hr).1)).1 py]
  · simp only [List.map_append]
    have pa : (a₁.map (projRow lv out.fields)).Perm (a₂.map (projRow lv out.fields)) := by
      split at px
      · exact (wmap x hl₁ hw₁ a₁ a₂ (fun r hr => (hx₁.2 r hr).1) (fun r hr => (hx₂.2 r hr).1)).1 px ▸ List.Perm.refl _
      · exact (wmap x hl₁ hw₁ a₁ a₂ (fun r hr => (hx₁.2 r hr).1) (fun r hr => (hx₂.2 r hr).1)).2 px
    have pb : (b₁.map (projRow lv out.fields)).Perm (b₂.map (projRow lv out.fields)) := by
      split at py
      · exact (wmap y hl₂ hw₂ b₁ b₂ (fun r hr => (hy₁.2 r hr).1) (fun r hr => (hy₂.2 r hr).1)).1 py ▸ List.Perm.refl _
      · exact (wmap y hl₂ hw₂ b₁ b₂ (fun r hr => (hy₁.2 r hr).1) (fun r hr => (hy₂.2 r hr).1)).2 py
    exact pa.append pb

end DanaCore
