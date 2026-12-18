import DanaCore.Eval

namespace DanaCore

def visibleRow (L : TagSet) (t : TableTy) (r : List Value) : List Value :=
  (t.fields.zip r).filterMap fun (f,v) => if f.label.within L then some v else none

def lowTable (L : TagSet) (t : TableTy) (a b : Rows) : Prop :=
  t.membership.within L = true →
    if t.order.within L then a.map (visibleRow L t) = b.map (visibleRow L t)
    else (a.map (visibleRow L t)).Perm (b.map (visibleRow L t))

def redactedTags (tags : TagSet) : String :=
  "[REDACTED:" ++ String.intercalate "," ((tags.mergeSort (· ≤ ·)).eraseDups) ++ "]"

def detHandle : Payload → String
  | .text s =>
    let bs := s.toUTF8.data
    "[UNTRUSTED_DET:len=" ++ toString bs.size ++ ":hex=" ++ bytesHex bs ++ "]"
  | .bytes bs =>
    "[UNTRUSTED_DET:len=" ++ toString bs.size ++ ":hex=" ++ bytesHex bs ++ "]"
  | _ => ""

def renderVisible (handle : Payload → String) (L : TagSet) : List Field → List Value → List Sx
  | [],_ => []
  | f::fs,vs =>
    if !f.label.within L then
      .str (redactedTags f.label.tags) :: renderVisible handle L fs vs
    else match vs with
      | [] => []
      | v::rest =>
        let cell := if f.label.trust == .untrusted && (f.ty.base == .text || f.ty.base == .bytes) && v.payload != .none
          then Sx.str (handle v.payload) else put v
        cell :: renderVisible handle L fs rest

def rendered (handle : Payload → String) (L : TagSet) (t : TableTy) (r : List Value) : String :=
  (Sx.seq (renderVisible handle L t.fields (visibleRow L t r))).render

def observeBag (handle : Payload → String) (L : TagSet) (t : TableTy) (rows : Rows) : Option (List String) :=
  if !t.membership.within L || t.membership.trust == .untrusted then none else
    let xs := rows.map (rendered handle L t)
    some (if t.order.within L && t.order.trust == .trusted then xs else xs.mergeSort)

def observeRows (handle : Payload → String) (L : TagSet) (t : TableTy) (rows : Rows) : Option (List String) :=
  if !t.membership.within L || t.membership.trust == .untrusted || !t.outcome.within L then none else
    let xs := rows.map (rendered handle L t)
    some (if t.order.within L && t.order.trust == .trusted then xs else xs.mergeSort)

theorem sorted_bag {a b : List String} (h : a.Perm b) : a.mergeSort = b.mergeSort := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · exact fun _ _ _ _ => Std.le_antisymm
  · exact List.pairwise_mergeSort (le := fun x y => decide (x ≤ y))
      (by simp; exact fun _ _ _ => Std.le_trans) (by simp; exact fun _ _ => Std.le_total) a |>.imp (by simp)
  · exact List.pairwise_mergeSort (le := fun x y => decide (x ≤ y))
      (by simp; exact fun _ _ _ => Std.le_trans) (by simp; exact fun _ _ => Std.le_total) b |>.imp (by simp)
  · exact (List.mergeSort_perm _ _).trans (h.trans (List.mergeSort_perm _ _).symm)

theorem observeBag_respects_low (handle L t a b) (same : lowTable L t a b) :
    observeBag handle L t a = observeBag handle L t b := by
  unfold observeBag
  split
  · rfl
  · rename_i visible
    simp at visible
    specialize same visible.1
    let printRow := fun r => (Sx.seq (renderVisible handle L t.fields r)).render
    have factor (xs : Rows) : xs.map (rendered handle L t) = (xs.map (visibleRow L t)).map printRow := by
      rw [List.map_map]
      rfl
    rw [factor,factor]
    split at same <;> rename_i h
    · simp [h,same]
    · simp only [h,Bool.false_and,Bool.false_eq_true,↓reduceIte,sorted_bag (same.map printRow)]

theorem observer_respects_low (handle L t a b) (same : lowTable L t a b) :
    observeRows handle L t a = observeRows handle L t b := by
  unfold observeRows
  split
  · rfl
  · rename_i visible
    simp at visible
    specialize same visible.1.1
    let printRow := fun r => (Sx.seq (renderVisible handle L t.fields r)).render
    have factor (xs : Rows) : xs.map (rendered handle L t) = (xs.map (visibleRow L t)).map printRow := by
      rw [List.map_map]
      rfl
    rw [factor,factor]
    split at same <;> rename_i h
    · simp [h,same]
    · simp only [h,Bool.false_and,Bool.false_eq_true,↓reduceIte,sorted_bag (same.map printRow)]

theorem lift_permutation {α β : Type} (f : α → β) {xs ys : List β} (p : xs.Perm ys)
    (zs : List α) (h : zs.map f = xs) :
    ∃ ws, zs.Perm ws ∧ ws.map f = ys := by
  induction p generalizing zs with
  | nil =>
    cases zs <;> simp_all
  | cons x _ ih =>
    cases zs with
    | nil => simp at h
    | cons z zs =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨ws,perm,eq⟩ := ih zs h.2
      exact ⟨z::ws,perm.cons z,by simp [eq,h.1]⟩
  | swap x y tail =>
    cases zs with
    | nil => simp at h
    | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨b::a::rest,.swap b a rest,by simp [h.1,h.2.1,h.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨mid,p₁,h₁⟩ := ih₁ zs h
    obtain ⟨out,p₂,h₂⟩ := ih₂ mid h₁
    exact ⟨out,p₁.trans p₂,h₂⟩

theorem couple_visible_bags (L t) {a b shuffled : Rows}
    (same : (a.map (visibleRow L t)).Perm (b.map (visibleRow L t)))
    (draw : a.Perm shuffled) :
    ∃ other, b.Perm other ∧ other.map (visibleRow L t) = shuffled.map (visibleRow L t) := by
  exact lift_permutation _ (same.symm.trans (draw.map _)) b rfl

end DanaCore

namespace DanaCore

inductive Transcript where
  | withheld
  | failure (code : Code)
  | success (outputs : List (Nat × List String)) (tests : List Bool)
  deriving BEq, Repr

def renderTranscript : Transcript → String
  | .withheld => "(withheld)\n"
  | .failure code => (Sx.seq [.atom "failure", put code]).render ++ "\n"
  | .success outputs tests => (Sx.seq [.atom "success", put outputs, put tests]).render ++ "\n"

def observeIntent (handle : Payload → String) (L : TagSet) (p : Program) (x : Intent) :=
  p.sinks[x.sink]?.bind fun s =>
    (observeRows handle L s.ty.input x.rows).map fun rows => (x.sink,rows)

def observeReleasedIntent (handle : Payload → String) (L : TagSet) (p : Program) (ctx : Option Context)
    (x : Intent) :=
  p.sinks[x.sink]?.bind fun s =>
    if (sinkResidualOutcome p ctx s.plan).within L then
      (observeBag handle L s.ty.input x.rows).map fun rows => (x.sink,rows)
    else none

def hasVisibleSinkOutcome (p : Program) (ctx : Option Context) (L : TagSet) : Bool :=
  p.sinks.any fun s => (sinkResidualOutcome p ctx s.plan).within L

def transcript (handle : Payload → String) (L : TagSet) (p : Program) (r : Result) : Transcript :=
  if !(jobOutcome p).within L then .withheld else
  match r with
  | .error code label => if label.within L then .failure code else .withheld
  | .ok _ intents tests => .success (intents.filterMap (observeIntent handle L p)) tests

def releasedTranscript (handle : Payload → String) (L : TagSet) (p : Program) (ctx : Option Context)
    (r : Result) : Transcript :=
  if (jobOutcome p).within L then transcript handle L p r
  else match ctx with
    | none => .withheld
    | some c =>
      if !c.exportEnabled || !hasVisibleSinkOutcome p (some c) L then .withheld
      else match r with
        | .error .. => .withheld
        | .ok _ intents tests =>
          .success (intents.filterMap (observeReleasedIntent handle L p (some c))) tests

def observe (handle : Payload → String) (L : TagSet) (p : Program) (run : Execution) :=
  transcript handle L p run.result

def observeReleased (handle : Payload → String) (L : TagSet) (p : Program) (ctx : Option Context)
    (run : Execution) :=
  releasedTranscript handle L p ctx run.result

theorem protected_agent_ack (handle p) (hidden : (jobOutcome p).within [] = false) (run : Execution) :
    observe handle [] p run = Transcript.withheld := by
  simp [observe,transcript,hidden]

theorem intent_respects_low (handle L) (p : Program) (i : Nat) (s : Sink) (a b : Rows) (lookup : p.sinks[i]? = some s)
    (same : lowTable L s.ty.input a b) :
    observeIntent handle L p ⟨i,a⟩ = observeIntent handle L p ⟨i,b⟩ := by
  simp [observeIntent,lookup,observer_respects_low handle L _ _ _ same]

end DanaCore
