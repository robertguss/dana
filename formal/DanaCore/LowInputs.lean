import DanaCore.Soundness

namespace DanaCore

theorem within_join (a b : Label) (L) :
    (a.join b).within L = true ↔ a.within L = true ∧ b.within L = true := by
  simp [Label.within,Label.join,List.all_eq_true]
  grind

theorem within_fold (labels : List Label) (initial L)
    (visible : (labels.foldl Label.join initial).within L) :
    initial.within L = true ∧ ∀ l ∈ labels, l.within L = true := by
  induction labels generalizing initial with
  | nil => exact ⟨visible,by simp⟩
  | cons x xs ih =>
    obtain ⟨both,rest⟩ := ih _ visible
    obtain ⟨start,head⟩ := (within_join _ _ _).mp both
    exact ⟨start,by simpa [head] using rest⟩

theorem table_visible (t L) (visible : TableTy.all t |>.within L) :
    t.membership.within L = true ∧ t.order.within L = true ∧
    ∀ f ∈ t.fields, f.label.within L = true := by
  unfold TableTy.all at visible
  rw [← List.foldl_map (f := Field.label) (g := Label.join)] at visible
  obtain ⟨axes,fields⟩ := within_fold _ _ _ visible
  obtain ⟨m,o⟩ := (within_join _ _ _).mp axes
  exact ⟨m,o,fun f h => fields _ (List.mem_map.mpr ⟨f,h,rfl⟩)⟩

theorem admission_label {p i s ctx} (check : checkSource p i s ctx = .ok ()) :
    s.ty.accepted.outcome = admissionOutcome s := by
  unfold checkSource at check
  split at check <;> try contradiction
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,eq,_⟩ := ok_bind check
  simp [require] at eq
  exact eq.2

theorem job_sources {p ctx L} (checked : check p ctx = .ok ()) (visible : (jobOutcome p).within L) :
    ∀ s ∈ p.sources, s.ty.accepted.all.within L = true := by
  intro s mem
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have pair : (s,i) ∈ p.sources.zipIdx := by
    simp [List.mem_zipIdx_iff_le_and_getElem?_sub,hi]
  have label := admission_label ((graph_checked checked).1 _ pair)
  unfold jobOutcome at visible
  have outcome : s.ty.accepted.outcome.within L = true :=
    (within_fold _ _ _ visible).2 _ (by simp; grind)
  rw [label] at outcome
  exact outcome

def lowValues (L : TagSet) : List Field → List Value → List Value
  | [],vs => vs
  | _::_,[] => []
  | f::fs,v::vs => if f.label.within L then v :: lowValues L fs vs else lowValues L fs vs

def lowRecord (L : TagSet) (t : TableTy) : Record → Record
  | .row vs => .row (lowValues L t.fields vs)
  | .invalid n k => if t.all.within L then .invalid n k else .invalid "" ""

def lowSource (L : TagSet) (t : TableTy) (a b : Input) :=
  t.membership.within L = true →
    let x := (inputRecords a).map (lowRecord L t)
    let y := (inputRecords b).map (lowRecord L t)
    if t.order.within L then x = y else x.Perm y

def lowInputs (L : TagSet) : List Source → List Input → List Input → Prop
  | [],[],[] => True
  | s::ss,a::xs,b::ys =>
    lowSource L s.ty.accepted a b ∧ lowInputs L ss xs ys
  | _,_,_ => False

theorem full_values (L fs vs) (visible : ∀ f ∈ fs, f.label.within L = true) :
    lowValues L fs vs = vs := by
  induction fs generalizing vs with
  | nil => rfl
  | cons f fs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp [lowValues,visible f List.mem_cons_self,ih vs (fun x h => visible x (List.mem_cons_of_mem _ h))]

theorem full_records {L t a b} (visible : t.all.within L = true) (same : lowSource L t a b) :
    inputRecords a = inputRecords b := by
  obtain ⟨m,o,fields⟩ := table_visible _ _ visible
  have identity : lowRecord L t = id := by
    funext r
    cases r <;> simp [lowRecord,visible,full_values _ _ _ fields]
  simpa [o,identity] using same m

theorem public_preparation (L i ss xs ys a b)
    (visible : ∀ s ∈ ss, s.ty.accepted.all.within L = true)
    (same : lowInputs L ss xs ys)
    (left : prepareFrom i ss xs = some a) (right : prepareFrom i ss ys = some b) :
    a = b := by
  induction ss generalizing i xs ys a b with
  | nil => cases xs <;> cases ys <;> simp_all [prepareFrom]
  | cons s ss ih =>
    cases xs <;> cases ys <;> simp [prepareFrom] at left right
    simp only [Option.bind_eq_some_iff] at left right
    obtain ⟨_,hx,_,tx,eq⟩ := left
    obtain ⟨_,hy,_,ty,eq'⟩ := right
    cases eq
    cases eq'
    have all := visible s List.mem_cons_self
    rw [lowInputs] at same
    rw [← source_admitted hx, ← source_admitted hy, full_records all same.1,
      ih _ _ _ _ _ (fun x h => visible x (List.mem_cons_of_mem _ h)) same.2 tx ty]

end DanaCore
