import DanaCore.Keys
import DanaCore.Derivations
import DanaCore.Projection

namespace DanaCore

theorem source_admitted (ctx i s input events rows)
    (h : sourceRows ctx i s input = some (events,.ok rows)) :
    ∃ records, admitRows s records = .ok rows := by
  unfold sourceRows at h
  split at h <;> try contradiction
  · split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    have eq := h.2
    unfold Except.bind at eq
    split at eq <;> try contradiction
    exact ⟨_,eq⟩
  all_goals
    split at h <;> try contradiction
    exact ⟨_,(Prod.mk.inj (Option.some.inj h)).2⟩

theorem gathered_admission (ctx start ss xs results l inputs outcome)
    (prepared : prepareFrom ctx start ss xs = some results)
    (accepted : gather ss results l = .ok (inputs,outcome)) :
    ∀ (j : Nat) rows, inputs[j]? = some rows →
      ∃ s records, ss[j]? = some s ∧ admitRows s records = .ok rows := by
  induction ss generalizing start xs results l inputs with
  | nil =>
    cases xs <;> simp only [prepareFrom] at prepared <;> try contradiction
    cases prepared
    cases accepted
    simp
  | cons s ss ih =>
    cases xs <;> simp only [prepareFrom] at prepared <;> try contradiction
    simp only [bind,Option.bind] at prepared
    split at prepared <;> try contradiction
    rename_i result first
    dsimp only at prepared
    split at prepared <;> try contradiction
    rename_i rest tail
    obtain ⟨events,status⟩ := result
    cases prepared
    cases status with
    | error => cases accepted
    | ok rows =>
      rw [gather] at accepted
      cases eq : gather ss rest (l.join s.ty.accepted.outcome) with
      | error => rw [eq] at accepted; cases accepted
      | ok pair =>
        obtain ⟨more,last⟩ := pair
        rw [eq] at accepted
        cases accepted
        intro j x hx
        cases j with
        | zero =>
          cases hx
          obtain ⟨records,ok⟩ := source_admitted _ _ _ _ _ _ first
          exact ⟨s,records,rfl,ok⟩
        | succ j => exact ih _ _ _ _ _ tail eq j x hx

end DanaCore

namespace DanaCore

theorem read_type (p i ctx j arm t s) (src : p.sources[j]? = some s)
    (checked : inferPlan p i (.read j arm) ctx = .ok t) :
    if arm == .ok then t = {s.ty.accepted with grain := normalize s.ty.accepted.grain}
    else ∃ b, s.ty.quarantine = some b ∧ t = {b with grain := normalize b.grain} := by
  cases arm <;> simp only [inferPlan,inferRaw,src] at checked
  · obtain ⟨_,_,checked⟩ := ok_bind checked
    rename_i v eq
    cases eq
    obtain ⟨_,_,checked⟩ := ok_bind checked
    cases checked
    exact rfl
  · cases eq : s.ty.quarantine <;> rw [eq] at checked
    · cases checked
    · obtain ⟨_,first,checked⟩ := ok_bind checked
      cases first
      obtain ⟨_,_,checked⟩ := ok_bind checked
      cases checked
      simp

theorem admitted_read {p ctx i t j arm s records good bad}
    (checked : check p ctx = .ok ()) (src : p.sources[j]? = some s)
    (ok : admitRows s records = .ok (good,bad))
    (inferred : inferPlan p i (.read j arm) ctx = .ok t) :
    let rows := if arm == .ok then good else bad
    (∀ x ∈ rows, rowConforms t x) ∧ grainHolds t.names t.grain rows := by
  dsimp only
  have member : (s,j) ∈ p.sources.zipIdx := by
    simp [List.mem_zipIdx_iff_le_and_getElem?_sub,src]
  obtain ⟨accepted,rejected⟩ := checked_admission checked member ok
  obtain ⟨_,quarantine,grain⟩ := source_schema ((graph_checked checked).1 _ member)
  have ty := read_type p i ctx j arm t s src inferred
  split at ty <;> rename_i cond
  · rw [ite_eq_left cond,ty]
    refine ⟨accepted,normalize_sound (fun x h => by simpa [TableTy.names] using (accepted x h).1) ?_⟩
    change grainHolds s.ty.accepted.names s.ty.accepted.grain good
    rw [grain]
    apply normalize_sound (fun x h => by simpa [TableTy.names] using (accepted x h).1)
    exact ⟨by simp,collected_keys _ _ _ _ _ _ _ (by simp [sourceKeys]) ok⟩
  · obtain ⟨b,h,eq⟩ := ty
    rw [ite_eq_right cond,eq]
    refine ⟨rejected b h,normalize_sound (fun x hx => by simpa [TableTy.names] using (rejected b h x hx).1) ?_⟩
    rw [quarantine] at h
    unfold declaredQuarantine at h
    split at h <;> try contradiction
    cases h
    refine ⟨by simp,?_⟩
    intro k hk
    simp at hk
    subst k
    have unique := (quarantine_sound _ _ _ ok).1
    rw [keyUnique,List.pairwise_map]
    apply (List.pairwise_map.mp unique).imp_of_mem
    intro a b ha hb ne same
    obtain ⟨_,_,_,_,_,_,rfl⟩ := (quarantine_sound _ _ _ ok).2 a ha
    obtain ⟨_,_,_,_,_,_,rfl⟩ := (quarantine_sound _ _ _ ok).2 b hb
    apply ne
    simpa [project,TableTy.names,List.lookup] using congrArg List.head? same

theorem evaluated_read (r sources) (i : Nat) (t : TableTy) (j : Nat) (arm : Arm) (rows : Rows)
    (checked : check r.program (some r.context) = .ok ())
    (prepared : prepareSources r.program r.context r.live = some sources)
    (plan : r.program.plans[i]? = some ⟨t,.read j arm⟩)
    (found : (evaluatedPrefix r sources).bags[i]? = some rows) :
    (∀ x ∈ rows, rowConforms t x) ∧ grainHolds t.names t.grain rows := by
  unfold evaluatedPrefix at found
  split at found
  · simp at found
  rename_i inputs outcome gathered
  obtain ⟨q,prior,lookup,inferred,_,_,run⟩ := checked_derivation _ _ _ _ _ checked found
  rw [plan] at lookup
  cases lookup
  simp only [evalPlan] at run
  cases input : inputs[j]? with
  | none => simp [input] at run
  | some pair =>
    obtain ⟨good,bad⟩ := pair
    simp only [List.getElem?_toArray,input] at run
    cases run
    obtain ⟨s,records,src,ok⟩ := gathered_admission _ _ _ _ _ _ _ _ prepared gathered j _ input
    exact admitted_read checked src ok inferred

end DanaCore
