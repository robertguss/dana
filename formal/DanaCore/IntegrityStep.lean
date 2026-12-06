import DanaCore.IntegritySource
import DanaCore.ConfHelpers
import DanaCore.SinkSafety

namespace DanaCore

theorem gather_trust {p : Program} {ctx : Context} {idx : Nat}
    {ss : List Source} {as bs : List Input} {x y : List SourceResult}
    {l₁ l₂ o₁ o₂ : Label} {ins₁ ins₂ : List (Rows × Rows)}
    (hchk : ∀ j s, ss[j]? = some s → checkSource p (idx + j) s (some ctx) = .ok ())
    (ht : trustedInputs ss as bs)
    (hp₁ : prepareFrom ctx idx ss as = some x) (hp₂ : prepareFrom ctx idx ss bs = some y)
    (hg₁ : gather ss x l₁ = .ok (ins₁,o₁)) (hg₂ : gather ss y l₂ = .ok (ins₂,o₂)) :
    ∀ (j : Nat) (s : Source) (p₁ p₂ : Rows × Rows), ss[j]? = some s → ins₁[j]? = some p₁ → ins₂[j]? = some p₂ →
      projTable trustLevel s.ty.accepted p₁.1 p₂.1 ∧
      ∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy p₁.2 p₂.2 := by
  induction ss generalizing idx as bs x y l₁ l₂ ins₁ ins₂ with
  | nil => intro j _ _ _ hs; simp at hs
  | cons s ss ih =>
    cases as with
    | nil => cases ht
    | cons a as =>
      cases bs with
      | nil => cases ht
      | cons b bs =>
        unfold prepareFrom at hp₁ hp₂
        cases hu₁ : sourceRows ctx idx s a with
        | none => simp [hu₁] at hp₁
        | some u₁ =>
          cases hv₁ : prepareFrom ctx (idx + 1) ss as with
          | none => simp [hu₁,hv₁] at hp₁
          | some v₁ =>
            simp [hu₁,hv₁] at hp₁; subst hp₁
            cases hu₂ : sourceRows ctx idx s b with
            | none => simp [hu₂] at hp₂
            | some u₂ =>
              cases hv₂ : prepareFrom ctx (idx + 1) ss bs with
              | none => simp [hu₂,hv₂] at hp₂
              | some v₂ =>
                simp [hu₂,hv₂] at hp₂; subst hp₂
                unfold gather at hg₁ hg₂
                cases hus₁ : u₁.2 with
                | error _ => simp [hus₁] at hg₁
                | ok p₁' =>
                  cases hrest₁ : gather ss v₁ (l₁.join s.ty.accepted.outcome) with
                  | error _ => simp [hus₁,hrest₁,Functor.map,Except.map] at hg₁
                  | ok r₁ =>
                    simp only [hus₁,hrest₁,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at hg₁
                    obtain ⟨rfl,rfl⟩ := hg₁
                    cases hus₂ : u₂.2 with
                    | error _ => simp [hus₂] at hg₂
                    | ok p₂' =>
                      cases hrest₂ : gather ss v₂ (l₂.join s.ty.accepted.outcome) with
                      | error _ => simp [hus₂,hrest₂,Functor.map,Except.map] at hg₂
                      | ok r₂ =>
                        simp only [hus₂,hrest₂,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at hg₂
                        obtain ⟨rfl,rfl⟩ := hg₂
                        intro j s' p₁ p₂ hs hp1 hp2
                        cases j with
                        | zero =>
                          simp only [List.getElem?_cons_zero,Option.some.injEq] at hs hp1 hp2
                          subst hs; subst hp1; subst hp2
                          have hadm : ∀ {inp : Input} {sr : SourceResult} {pr : Rows × Rows},
                              sourceRows ctx idx s inp = some sr → sr.2 = .ok pr →
                              admitRows s (inputRecords inp) = .ok pr := by
                            intro inp sr pr hsr hu
                            unfold sourceRows at hsr
                            cases ha : s.ty.adapter <;> cases inp <;> simp [ha] at hsr
                            · obtain ⟨_,hsr⟩ := hsr; subst hsr; exact hu
                            · obtain ⟨_,hsr⟩ := hsr; subst hsr; exact hu
                            · obtain ⟨_,hsr⟩ := hsr
                              cases hk : httpsKeys ctx (.https _ _ _ _ _) s.ty.accepted.outcome with
                              | error _ => rw [hk] at hsr; cases hsr
                              | ok keys =>
                                rw [hk] at hsr; injection hsr with hsr; subst hsr; dsimp only at hu
                                cases hpg : (paginate idx _ _ _ keys _).2 with
                                | error _ => rw [hpg] at hu; cases hu
                                | ok _ => rw [hpg] at hu; exact hu
                          exact admitRows_trust (hchk 0 s rfl) ht.1 (hadm hu₁ hus₁) (hadm hu₂ hus₂)
                        | succ k =>
                          simp only [List.getElem?_cons_succ] at hs hp1 hp2
                          have hchk' : ∀ m s'', ss[m]? = some s'' → checkSource p (idx + 1 + m) s'' (some ctx) = .ok () := by
                            intro m s'' hm
                            rw [show idx + 1 + m = idx + (m + 1) by omega]; exact hchk (m + 1) s'' hm
                          exact ih hchk' ht.2 hv₁ hv₂ hrest₁ hrest₂ k s' p₁ p₂ hs hp1 hp2

theorem gather_control_eq {p : Program} {ctx : Context} {idx : Nat}
    {ss : List Source} {as bs : List Input} {x y : List SourceResult} {l₁ l₂ : Label}
    (hchk : ∀ j s, ss[j]? = some s → checkSource p (idx + j) s (some ctx) = .ok ())
    (hctrl : ss.all sourceControlTrusted = true)
    (ht : trustedInputs ss as bs)
    (hcf₁ : dbInputsConform ss as) (hcf₂ : dbInputsConform ss bs)
    (htr : constraintTraces ss as = constraintTraces ss bs)
    (hp₁ : prepareFrom ctx idx ss as = some x) (hp₂ : prepareFrom ctx idx ss bs = some y) :
    (∃ e l₁' l₂', gather ss x l₁ = .error (e,l₁') ∧ gather ss y l₂ = .error (e,l₂')) ∨
    (∃ ins₁ ins₂ o₁ o₂, gather ss x l₁ = .ok (ins₁,o₁) ∧ gather ss y l₂ = .ok (ins₂,o₂) ∧
      ∀ (j : Nat) (s : Source) (p₁ p₂ : Rows × Rows), ss[j]? = some s → ins₁[j]? = some p₁ → ins₂[j]? = some p₂ →
        projTable trustLevel s.ty.accepted p₁.1 p₂.1 ∧
        ∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy p₁.2 p₂.2) := by
  induction ss generalizing idx as bs x y l₁ l₂ with
  | nil =>
    cases as <;> cases bs <;> try cases ht
    unfold prepareFrom at hp₁ hp₂; cases hp₁; cases hp₂
    right; exact ⟨[],[],l₁,l₂,rfl,rfl,fun _ _ _ _ hs => by simp at hs⟩
  | cons s ss ih =>
    cases as with
    | nil => cases ht
    | cons a as =>
      cases bs with
      | nil => cases ht
      | cons b bs =>
        simp only [List.all_cons,Bool.and_eq_true] at hctrl
        simp only [constraintTraces,List.zip_cons_cons,List.map_cons,List.cons.injEq] at htr
        unfold prepareFrom at hp₁ hp₂
        cases hu₁ : sourceRows ctx idx s a with
        | none => simp [hu₁] at hp₁
        | some u₁ =>
          cases hv₁ : prepareFrom ctx (idx + 1) ss as with
          | none => simp [hu₁,hv₁] at hp₁
          | some v₁ =>
            simp [hu₁,hv₁] at hp₁; subst hp₁
            cases hu₂ : sourceRows ctx idx s b with
            | none => simp [hu₂] at hp₂
            | some u₂ =>
              cases hv₂ : prepareFrom ctx (idx + 1) ss bs with
              | none => simp [hu₂,hv₂] at hp₂
              | some v₂ =>
                simp [hu₂,hv₂] at hp₂; subst hp₂
                have hhm : s.ty.accepted.membership.trust = .trusted := by
                  unfold sourceControlTrusted at hctrl
                  cases ha : s.ty.adapter <;> simp [ha] at hctrl
                  · exact ((trust_join_eq _ _).mp hctrl.1.1.1).1
                  · exact ((trust_join_eq _ _).mp hctrl.1).1
                  · exact ((trust_join_eq _ _).mp hctrl.1).1
                have hsrc_eq : (∃ e, u₁.2 = .error e ∧ u₂.2 = .error e) ∨
                    (∃ p₁ p₂, u₁.2 = .ok p₁ ∧ u₂.2 = .ok p₂ ∧
                      projTable trustLevel s.ty.accepted p₁.1 p₂.1 ∧
                      ∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy p₁.2 p₂.2) := by
                  have had := admitRows_control_eq (hchk 0 s rfl) hctrl.1 ht.1 hcf₁.1 hcf₂.1 htr.1
                  unfold sourceRows at hu₁ hu₂
                  cases ha : s.ty.adapter <;> cases a <;> cases b <;> simp [ha] at hu₁ hu₂
                  · obtain ⟨_,hu₁⟩ := hu₁; obtain ⟨_,hu₂⟩ := hu₂; subst hu₁; subst hu₂
                    rcases had with ⟨e,he1,he2⟩ | ⟨g₁,b₁,g₂,b₂,h1,h2,hp,hq⟩
                    · exact Or.inl ⟨e,he1,he2⟩
                    · exact Or.inr ⟨(g₁,b₁),(g₂,b₂),h1,h2,hp,hq⟩
                  · obtain ⟨_,hu₁⟩ := hu₁; obtain ⟨_,hu₂⟩ := hu₂; subst hu₁; subst hu₂
                    rcases had with ⟨e,he1,he2⟩ | ⟨g₁,b₁,g₂,b₂,h1,h2,hp,hq⟩
                    · exact Or.inl ⟨e,he1,he2⟩
                    · exact Or.inr ⟨(g₁,b₁),(g₂,b₂),h1,h2,hp,hq⟩
                  · obtain ⟨_,hu₁⟩ := hu₁; obtain ⟨_,hu₂⟩ := hu₂
                    cases hk : httpsKeys ctx (.https _ _ _ _ _) s.ty.accepted.outcome with
                    | error _ => rw [hk] at hu₁; cases hu₁
                    | ok keys =>
                      rw [hk] at hu₁ hu₂
                      injection hu₁ with hu₁; injection hu₂ with hu₂; subst hu₁; subst hu₂
                      dsimp only
                      have hmeta := (ht.1 hhm).2
                      simp only [ha] at hmeta
                      rw [hmeta]
                      cases hpg : (paginate idx _ _ _ keys _).2 with
                      | error e => exact Or.inl ⟨e,rfl,rfl⟩
                      | ok _ =>
                        simp only [Except.bind]
                        rcases had with ⟨e,he1,he2⟩ | ⟨g₁,b₁,g₂,b₂,h1,h2,hp,hq⟩
                        · exact Or.inl ⟨e,he1,he2⟩
                        · exact Or.inr ⟨(g₁,b₁),(g₂,b₂),h1,h2,hp,hq⟩
                unfold gather
                rcases hsrc_eq with ⟨e,he1,he2⟩ | ⟨p₁,p₂,hp1,hp2,hpr,hqr⟩
                · left; exact ⟨e,l₁.join s.ty.accepted.outcome,l₂.join s.ty.accepted.outcome,
                    by simp [he1,throw,throwThe,MonadExceptOf.throw],
                    by simp [he2,throw,throwThe,MonadExceptOf.throw]⟩
                · simp only [hp1,hp2]
                  have hchk' : ∀ m s'', ss[m]? = some s'' → checkSource p (idx + 1 + m) s'' (some ctx) = .ok () := by
                    intro m s'' hm
                    rw [show idx + 1 + m = idx + (m + 1) by omega]; exact hchk (m + 1) s'' hm
                  rcases ih hchk' hctrl.2 ht.2 hcf₁.2 hcf₂.2 htr.2 hv₁ hv₂
                      (l₁ := l₁.join s.ty.accepted.outcome) (l₂ := l₂.join s.ty.accepted.outcome) with
                    ⟨e,l1',l2',hge1,hge2⟩ | ⟨ins₁,ins₂,o₁,o₂,hgo1,hgo2,hrest⟩
                  · left; exact ⟨e,l1',l2',by simp [hge1,Bind.bind,Except.bind],by simp [hge2,Bind.bind,Except.bind]⟩
                  · right
                    refine ⟨p₁::ins₁,p₂::ins₂,o₁,o₂,
                      by simp [hgo1,Bind.bind,Except.bind,Pure.pure,Except.pure],
                      by simp [hgo2,Bind.bind,Except.bind,Pure.pure,Except.pure],?_⟩
                    intro j s' q₁ q₂ hs hq1 hq2
                    cases j with
                    | zero =>
                      simp only [List.getElem?_cons_zero,Option.some.injEq] at hs hq1 hq2
                      subst hs; subst hq1; subst hq2; exact ⟨hpr,hqr⟩
                    | succ k =>
                      simp only [List.getElem?_cons_succ] at hs hq1 hq2
                      exact hrest k s' q₁ q₂ hs hq1 hq2

def textCells (fs : List Field) (vs : List Value) : List Value :=
  (fs.zip vs).filterMap fun (f,v) => if f.ty.base == .text then some v else none

theorem interpreting_text_eq {p : Program} {ctx : Context} {s : Sink} {r₁ r₂ : Rows}
    (hv : verifySink p s (some ctx) = .ok ())
    (hint : interpretsCells s = true)
    (htr : projTable trustLevel s.ty.input r₁ r₂) :
    r₁.map (projRow trustLevel s.ty.input.fields) = r₂.map (projRow trustLevel s.ty.input.fields) ∧
    r₁.map (textCells s.ty.input.fields) = r₂.map (textCells s.ty.input.fields) ∧
    (s.ty.input.fields.all (fun f => f.label.trust == .trusted) = true →
      typedBag s.ty.input r₁ → typedBag s.ty.input r₂ → r₁ = r₂) := by
  have hcheck : s.ty.input.axes.trust = .trusted ∧
      ∀ f ∈ s.ty.input.fields, f.ty.base = .text → f.label.trust = .trusted := by
    unfold interpretsCells at hint
    cases hd : s.ty.destination with
    | stdout => simp [hd] at hint
    | dbUpsert _ _ _ => simp [hd] at hint
    | file path priv san =>
      cases san with
      | true => simp [hd] at hint
      | false =>
        simp only [hd,Bool.and_eq_true] at hint
        obtain ⟨hdel,hhas⟩ := hint
        obtain ⟨ft,hft_m,hft_b⟩ := List.any_eq_true.mp hhas
        unfold verifySink at hv
        obtain ⟨_,_,hv⟩ := ok_bind hv
        simp only [hd] at hv
        obtain ⟨_,hfile,_⟩ := ok_bind hv
        obtain ⟨_,_,hfile⟩ := ok_bind hfile
        have hnot : (delimited path && !false &&
            s.ty.input.fields.any (fun f => f.ty.base == .text &&
              (f.label.trust == .untrusted || s.ty.input.axes.trust == .untrusted))) = false := by
          cases hc : (delimited path && !false &&
            s.ty.input.fields.any (fun f => f.ty.base == .text &&
              (f.label.trust == .untrusted || s.ty.input.axes.trust == .untrusted))) with
          | false => rfl
          | true =>
            rw [hc] at hfile
            simp only [↓reduceIte,Bind.bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at hfile
            cases hfile
        simp only [hdel,Bool.not_false,Bool.true_and,List.any_eq_false] at hnot
        have hax : s.ty.input.axes.trust = .trusted := by
          have := hnot ft hft_m
          simp only [hft_b,Bool.true_and] at this
          cases hx : s.ty.input.axes.trust with
          | trusted => rfl
          | untrusted => simp [hx] at this
        refine ⟨hax,fun f hf hb => ?_⟩
        have := hnot f hf
        simp only [hb,beq_self_eq_true,Bool.true_and] at this
        cases hl : f.label.trust with
        | trusted => rfl
        | untrusted => simp [hl] at this
  obtain ⟨hax,htext⟩ := hcheck
  obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
  have hproj : r₁.map (projRow trustLevel s.ty.input.fields) = r₂.map (projRow trustLevel s.ty.input.fields) := by
    have := htr (by simp [trustLevel,hm])
    simpa [trustLevel,ho] using this
  have hrow_text : ∀ (fs : List Field) (v₁ v₂ : List Value),
      (∀ f ∈ fs, f.ty.base = .text → f.label.trust = .trusted) →
      projRow trustLevel fs v₁ = projRow trustLevel fs v₂ →
      textCells fs v₁ = textCells fs v₂ := by
    intro fs
    induction fs with
    | nil => intro _ _ _ _; simp [textCells]
    | cons f fs ih =>
      intro v₁ v₂ htx hp
      cases v₁ with
      | nil =>
        cases v₂ with
        | nil => rfl
        | cons b bs =>
          simp only [projRow,List.zip_nil_right,List.zip_cons_cons,List.filterMap_nil,List.filterMap_cons] at hp
          simp only [textCells,List.zip_nil_right,List.zip_cons_cons,List.filterMap_nil,List.filterMap_cons]
          cases hb : f.ty.base == .text with
          | true =>
            have htrf := htx f List.mem_cons_self (beq_iff_eq.mp hb)
            simp [trustLevel,htrf] at hp
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte]
            have hnext : projRow trustLevel fs [] = projRow trustLevel fs bs := by
              unfold projRow
              simp only [List.zip_nil_right,List.filterMap_nil]
              cases hk : trustLevel.keep f.label with
              | true => simp [hk] at hp
              | false => simp only [hk,Bool.false_eq_true,↓reduceIte] at hp; exact hp
            have hih := ih [] bs (fun g hg => htx g (List.mem_cons_of_mem _ hg)) hnext
            simpa [textCells] using hih
      | cons a as =>
        cases v₂ with
        | nil =>
          simp only [projRow,List.zip_nil_right,List.zip_cons_cons,List.filterMap_nil,List.filterMap_cons] at hp
          simp only [textCells,List.zip_nil_right,List.zip_cons_cons,List.filterMap_nil,List.filterMap_cons]
          cases hb : f.ty.base == .text with
          | true =>
            have htrf := htx f List.mem_cons_self (beq_iff_eq.mp hb)
            simp [trustLevel,htrf] at hp
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte]
            have hnext : projRow trustLevel fs as = projRow trustLevel fs [] := by
              unfold projRow
              simp only [List.zip_nil_right,List.filterMap_nil]
              cases hk : trustLevel.keep f.label with
              | true => simp [hk] at hp
              | false => simp only [hk,Bool.false_eq_true,↓reduceIte] at hp; exact hp
            have hih := ih as [] (fun g hg => htx g (List.mem_cons_of_mem _ hg)) hnext
            simpa [textCells] using hih
        | cons b bs =>
          simp only [projRow,List.zip_cons_cons,List.filterMap_cons] at hp
          simp only [textCells,List.zip_cons_cons,List.filterMap_cons]
          cases hb : f.ty.base == .text with
          | true =>
            have htrf := htx f List.mem_cons_self (beq_iff_eq.mp hb)
            simp only [trustLevel,htrf,beq_self_eq_true,↓reduceIte,List.cons.injEq] at hp
            simp only [↓reduceIte,hp.1]
            exact congrArg (b :: ·) (ih as bs (fun g hg => htx g (List.mem_cons_of_mem _ hg)) hp.2)
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte]
            have hnext : projRow trustLevel fs as = projRow trustLevel fs bs := by
              unfold projRow
              cases hk : trustLevel.keep f.label with
              | false => simpa [hk] using hp
              | true => simp only [hk,↓reduceIte,List.cons.injEq] at hp; exact hp.2
            exact ih as bs (fun g hg => htx g (List.mem_cons_of_mem _ hg)) hnext
  refine ⟨hproj,?_,?_⟩
  · have hlen : r₁.length = r₂.length := by have := congrArg List.length hproj; simpa using this
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    simp only [List.getElem_map]
    have h1 : k < r₁.length := by simpa using hk1
    have h2 : k < r₂.length := by simpa using hk2
    have hp : projRow trustLevel s.ty.input.fields (r₁[k]'h1) =
        projRow trustLevel s.ty.input.fields (r₂[k]'h2) := by
      have := congrArg (·[k]?) hproj; simp [h1,h2] at this; exact this
    exact hrow_text s.ty.input.fields _ _ htext hp
  · intro hall ht₁ ht₂
    have hf : ∀ f ∈ s.ty.input.fields, trustLevel.keep f.label = true := by
      intro f hf; simp [trustLevel,List.all_eq_true.mp hall f hf]
    have h1 : r₁.map (projRow trustLevel s.ty.input.fields) = r₁ := by
      simpa [List.map_id] using List.map_congr_left (l := r₁)
        (f := projRow trustLevel s.ty.input.fields) (g := id) fun r hr => projRow_full trustLevel (ht₁.2 r hr).1 hf
    have h2 : r₂.map (projRow trustLevel s.ty.input.fields) = r₂ := by
      simpa [List.map_id] using List.map_congr_left (l := r₂)
        (f := projRow trustLevel s.ty.input.fields) (g := id) fun r hr => projRow_full trustLevel (ht₂.2 r hr).1 hf
    rw [h1,h2] at hproj; exact hproj

theorem makeIntent_control_eq {k : Nat} {s : Sink} {r₁ r₂ : Rows}
    (hctrl : sinkControlTrusted s = true)
    (ht₁ : typedBag s.ty.input r₁) (ht₂ : typedBag s.ty.input r₂)
    (htr : projTable trustLevel s.ty.input r₁ r₂) :
    (∃ e, makeIntent k s r₁ = .error e ∧ makeIntent k s r₂ = .error e) ∨
    (∃ i₁ i₂, makeIntent k s r₁ = .ok i₁ ∧ makeIntent k s r₂ = .ok i₂ ∧
      i₁.sink = i₂.sink ∧ projTable trustLevel s.ty.input i₁.rows i₂.rows) := by
  unfold makeIntent
  cases hd : s.ty.destination with
  | stdout =>
    right; exact ⟨⟨k,r₁⟩,⟨k,r₂⟩,rfl,rfl,rfl,htr⟩
  | dbUpsert db tbl keys =>
    unfold sinkControlTrusted at hctrl; rw [hd] at hctrl
    simp only [Bool.and_eq_true,beq_iff_eq] at hctrl
    obtain ⟨hax,hkl⟩ := hctrl
    unfold labelTrusted at hkl
    cases hlb : s.ty.input.labels keys with
    | error _ => rw [hlb] at hkl; cases hkl
    | ok lk =>
      rw [hlb] at hkl
      have hlkt : lk.trust = .trusted := by simpa using hkl
      obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
      have hproj : r₁.map (projRow trustLevel s.ty.input.fields) = r₂.map (projRow trustLevel s.ty.input.fields) := by
        have := htr (by simp [trustLevel,hm]); simpa [trustLevel,ho] using this
      have hkeys_eq : r₁.map (project s.ty.input.names keys) = r₂.map (project s.ty.input.names keys) := by
        have hlen : r₁.length = r₂.length := by have := congrArg List.length hproj; simpa using this
        apply List.ext_getElem (by simp [hlen])
        intro j hj1 hj2
        simp only [List.getElem_map]
        have h1 : j < r₁.length := by simpa using hj1
        have h2 : j < r₂.length := by simpa using hj2
        have hp : projRow trustLevel s.ty.input.fields (r₁[j]'h1) =
            projRow trustLevel s.ty.input.fields (r₂[j]'h2) := by
          have := congrArg (·[j]?) hproj; simp [h1,h2] at this; exact this
        exact projRow_project trustLevel hlb (by simp [trustLevel,hlkt])
          (ht₁.2 _ (List.getElem_mem h1)).1 (ht₂.2 _ (List.getElem_mem h2)).1 hp
      simp only [hkeys_eq]
      split
      · right; exact ⟨⟨k,r₁⟩,⟨k,r₂⟩,rfl,rfl,rfl,htr⟩
      · left; exact ⟨.duplicate,rfl,rfl⟩
  | file path priv san =>
    cases san with
    | false =>
      right; exact ⟨⟨k,r₁⟩,⟨k,r₂⟩,rfl,rfl,rfl,htr⟩
    | true =>
      right
      refine ⟨⟨k,r₁.map fun r => (s.ty.input.fields.zip r).map serializeCell⟩,
        ⟨k,r₂.map fun r => (s.ty.input.fields.zip r).map serializeCell⟩,rfl,rfl,rfl,?_⟩
      intro hm
      have htr' := htr hm
      let serTrust : List Value → List Value := fun vs =>
        let fsTr := s.ty.input.fields.filter (fun f => trustLevel.keep f.label)
        (fsTr.zip vs).map serializeCell
      have hser : ∀ r : List Value, r.length = s.ty.input.fields.length →
          projRow trustLevel s.ty.input.fields ((s.ty.input.fields.zip r).map serializeCell) =
          serTrust (projRow trustLevel s.ty.input.fields r) := by
        intro r hlen
        dsimp only [serTrust]
        have aux : ∀ (fs : List Field) (vs : List Value), vs.length = fs.length →
            ((fs.zip ((fs.zip vs).map serializeCell)).filterMap fun (f,v) =>
              if trustLevel.keep f.label then some v else none) =
            (((fs.filter (fun f => trustLevel.keep f.label)).zip
              ((fs.zip vs).filterMap fun (f,v) => if trustLevel.keep f.label then some v else none)).map serializeCell) := by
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
              cases hf : trustLevel.keep f.label with
              | false => simp [ih vs hl]
              | true => simp [ih vs hl]
        exact aux s.ty.input.fields r hlen
      have h1 : (r₁.map fun r => (s.ty.input.fields.zip r).map serializeCell).map (projRow trustLevel s.ty.input.fields) =
          (r₁.map (projRow trustLevel s.ty.input.fields)).map serTrust := by
        rw [List.map_map,List.map_map]
        exact List.map_congr_left fun r hr => hser r (ht₁.2 r hr).1
      have h2 : (r₂.map fun r => (s.ty.input.fields.zip r).map serializeCell).map (projRow trustLevel s.ty.input.fields) =
          (r₂.map (projRow trustLevel s.ty.input.fields)).map serTrust := by
        rw [List.map_map,List.map_map]
        exact List.map_congr_left fun r hr => hser r (ht₂.2 r hr).1
      rw [h1,h2]
      cases ho : trustLevel.keep s.ty.input.order with
      | true => simp only [ho,↓reduceIte] at htr' ⊢; rw [htr']
      | false => simp only [ho,Bool.false_eq_true,↓reduceIte] at htr' ⊢; exact htr'.map serTrust

theorem stage_control_eq {p : Program} {ctx : Context}
    {bags₁ bags₂ : Array Rows} {idx : Nat} {ss : List Sink} {l₁ l₂ : Label}
    (hchk : check p (some ctx) = .ok ())
    (hsub : ∀ s ∈ ss, s ∈ p.sinks)
    (hctrl : ss.all sinkControlTrusted = true)
    (ht₁ : typedBags p bags₁) (ht₂ : typedBags p bags₂)
    (hsz₁ : bags₁.size = p.plans.length) (hsz₂ : bags₂.size = p.plans.length)
    (hbags : ∀ (i : Nat) (q : Plan) (r₁ r₂ : Rows), p.plans[i]? = some q →
      bags₁[i]? = some r₁ → bags₂[i]? = some r₂ → projTable trustLevel q.ty r₁ r₂) :
    (∃ e d₁ d₂, stage bags₁ idx ss l₁ = .error (e,d₁) ∧ stage bags₂ idx ss l₂ = .error (e,d₂)) ∨
    (∃ is₁ is₂ d₁ d₂, stage bags₁ idx ss l₁ = .ok (is₁,d₁) ∧ stage bags₂ idx ss l₂ = .ok (is₂,d₂) ∧
      is₁.length = ss.length ∧ is₂.length = ss.length ∧
      ∀ k s i₁ i₂, ss[k]? = some s → is₁[k]? = some i₁ → is₂[k]? = some i₂ →
        i₁.sink = idx + k ∧ i₂.sink = idx + k ∧ projTable trustLevel s.ty.input i₁.rows i₂.rows) := by
  induction ss generalizing idx l₁ l₂ with
  | nil =>
    right; exact ⟨[],[],l₁,l₂,rfl,rfl,rfl,rfl,fun _ _ _ _ hs => by simp at hs⟩
  | cons s ss ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hctrl
    have hsm : s ∈ p.sinks := hsub s List.mem_cons_self
    have hv := (checked_sink hchk s hsm).1
    have hq_ex : ∃ q, p.plans[s.plan]? = some q ∧ q.ty = s.ty.input := by
      unfold verifySink at hv
      obtain ⟨_,hreq,_⟩ := ok_bind hv
      unfold require at hreq; split at hreq <;> try cases hreq
      rename_i hc; simp only [Bool.and_eq_true,beq_iff_eq] at hc
      cases hq : p.plans[s.plan]? with
      | none => rw [hq] at hc; simp at hc
      | some q => rw [hq] at hc; simp at hc; exact ⟨q,rfl,hc.1.2⟩
    obtain ⟨q,hq,hqty⟩ := hq_ex
    have hlt : s.plan < p.plans.length := (List.getElem?_eq_some_iff.mp hq).1
    have hb1_ex : ∃ r₁, bags₁[s.plan]? = some r₁ :=
      ⟨bags₁[s.plan]'(by omega),Array.getElem?_eq_getElem (by omega)⟩
    have hb2_ex : ∃ r₂, bags₂[s.plan]? = some r₂ :=
      ⟨bags₂[s.plan]'(by omega),Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨r₁,hb₁⟩ := hb1_ex
    obtain ⟨r₂,hb₂⟩ := hb2_ex
    have htr : projTable trustLevel s.ty.input r₁ r₂ := by
      rw [← hqty]; exact hbags s.plan q r₁ r₂ hq hb₁ hb₂
    have htb₁ : typedBag s.ty.input r₁ := by rw [← hqty]; exact typed_lookup ht₁ hq hb₁
    have htb₂ : typedBag s.ty.input r₂ := by rw [← hqty]; exact typed_lookup ht₂ hq hb₂
    unfold stage
    rw [hb₁,hb₂]; dsimp only
    rcases makeIntent_control_eq (k := idx) hctrl.1 htb₁ htb₂ htr with
      ⟨e,he1,he2⟩ | ⟨i₁,i₂,hi1,hi2,_,hpr⟩
    · left; exact ⟨e,_,_,by rw [he1],by rw [he2]⟩
    · rw [hi1,hi2]; dsimp only
      have hs1 := intent_index hi1
      have hs2 := intent_index hi2
      have hst_next : ∀ (n₁ n₂ : Label),
          (∃ e d₁ d₂, stage bags₁ (idx + 1) ss n₁ = .error (e,d₁) ∧ stage bags₂ (idx + 1) ss n₂ = .error (e,d₂)) ∨
          (∃ is₁ is₂ d₁ d₂, stage bags₁ (idx + 1) ss n₁ = .ok (is₁,d₁) ∧ stage bags₂ (idx + 1) ss n₂ = .ok (is₂,d₂) ∧
            is₁.length = ss.length ∧ is₂.length = ss.length ∧
            ∀ k t x₁ x₂, ss[k]? = some t → is₁[k]? = some x₁ → is₂[k]? = some x₂ →
              x₁.sink = idx + 1 + k ∧ x₂.sink = idx + 1 + k ∧ projTable trustLevel t.ty.input x₁.rows x₂.rows) :=
        fun n₁ n₂ => ih (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) hctrl.2 (idx := idx + 1) (l₁ := n₁) (l₂ := n₂)
      cases s.ty.destination <;> dsimp only
      all_goals
        rcases hst_next _ _ with
          ⟨e,d1,d2,hse1,hse2⟩ | ⟨is₁,is₂,d1,d2,hso1,hso2,hl1,hl2,hrest⟩
        · left; exact ⟨e,d1,d2,by rw [hse1],by rw [hse2]⟩
        · right
          refine ⟨i₁::is₁,i₂::is₂,d1,d2,by rw [hso1],by rw [hso2],by simp [hl1],by simp [hl2],?_⟩
          intro k t x₁ x₂ ht hx1 hx2
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero,Option.some.injEq] at ht hx1 hx2
            subst ht; subst hx1; subst hx2
            exact ⟨by simpa using hs1,by simpa using hs2,hpr⟩
          | succ k =>
            simp only [List.getElem?_cons_succ] at ht hx1 hx2
            obtain ⟨hs1',hs2',hpr'⟩ := hrest k t x₁ x₂ ht hx1 hx2
            exact ⟨by omega,by omega,hpr'⟩

end DanaCore
