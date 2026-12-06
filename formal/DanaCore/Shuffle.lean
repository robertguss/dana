import DanaCore.Confidentiality

namespace DanaCore

private def underHead (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + 1

private def swapHead : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => i+2

private def transports {α : Type} (a b : List α) (f : Nat → Nat) : Prop :=
  ((List.range a.length).map f).Perm (List.range b.length) ∧ ∀ i, a[i]? = b[f i]?

private theorem extend_transport {α : Type} {a b : List α} {f} (x : α)
    (h : transports a b f) : transports (x::a) (x::b) (underHead f) := by
  constructor
  · simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    have step := (h.1.map Nat.succ).cons 0
    rw [List.map_map] at step
    exact step
  · intro i
    cases i <;> simp [underHead,h.2]

private theorem compose_transport {α : Type} {a b c : List α} {f g}
    (h : transports a b f) (k : transports b c g) : transports a c (g ∘ f) := by
  constructor
  · rw [← List.map_map]
    exact (h.1.map g).trans k.1
  · exact fun i => (h.2 i).trans (k.2 _)

private theorem swap_transport {α : Type} (a b : α) (xs : List α) :
    transports (a::b::xs) (b::a::xs) swapHead := by
  constructor
  · simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    exact .swap 0 1 _
  · intro i
    match i with
    | 0 | 1 | _+2 => rfl

private theorem indices {α : Type} {a b : List α} (h : a.Perm b) :
    ∃ f g, transports a b f ∧ transports b a g ∧
      (∀ i, g (f i) = i) ∧ (∀ i, f (g i) = i) := by
  induction h with
  | nil => exact ⟨id,id,⟨.nil,fun _ => rfl⟩,⟨.nil,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨f,g,h,k,l,r⟩ := ih
    refine ⟨underHead f,underHead g,extend_transport x h,extend_transport x k,?_,?_⟩
    all_goals intro i; cases i <;> simp [underHead,l,r]
  | swap x y xs =>
    have inv : ∀ i, swapHead (swapHead i) = i := by
      intro i
      match i with
      | 0 | 1 | _+2 => rfl
    exact ⟨swapHead,swapHead,swap_transport _ _ _,swap_transport _ _ _,inv,inv⟩
  | trans _ _ ih jk =>
    obtain ⟨f,g,h,k,l,r⟩ := ih
    obtain ⟨u,v,s,t,m,n⟩ := jk
    exact ⟨u ∘ f,g ∘ v,compose_transport h s,compose_transport t k,
      fun i => by simp [m,l],fun i => by simp [r,n]⟩

def draws (n : Nat) := {xs : List Nat // xs.Perm (List.range n)}

def drawn (L t) (a : Rows) (d : draws a.length) :=
  d.val.map fun i => a[i]?.map (visibleRow L t)

theorem uniform_coupling (L t) (a b : Rows)
    (h : (a.map (visibleRow L t)).Perm (b.map (visibleRow L t))) :
    ∃ (forward : draws a.length → draws b.length) (backward : draws b.length → draws a.length),
      (∀ d, backward (forward d) = d) ∧ (∀ d, forward (backward d) = d) ∧
      ∀ d, drawn L t a d = drawn L t b (forward d) := by
  obtain ⟨f,g,⟨pf,eq⟩,⟨pg,_⟩,l,r⟩ := indices h
  simp only [List.length_map,List.getElem?_map] at pf pg eq
  refine ⟨fun d => ⟨d.val.map f,(d.property.map f).trans pf⟩,
    fun d => ⟨d.val.map g,(d.property.map g).trans pg⟩,?_,?_,?_⟩
  · intro d
    apply Subtype.ext
    simp [Function.comp_def,l]
  · intro d
    apply Subtype.ext
    simp [Function.comp_def,r]
  · intro d
    simp only [drawn,List.map_map]
    exact List.map_inj_left.mpr (fun i _ => eq i)

end DanaCore

namespace DanaCore

theorem range_lookup (xs : List α) :
    (List.range xs.length).filterMap (fun i => xs[i]?) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
    exact congrArg (x :: ·) ih

theorem permuted_rows {xs : List α} {indices : List Nat}
    (valid : indices.mergeSort = List.range xs.length) :
    (indices.filterMap fun i => xs[i]?).Perm xs := by
  have order := (List.mergeSort_perm indices (fun a b => decide (a ≤ b))).symm
  rw [valid] at order
  have h := order.filterMap (fun i => xs[i]?)
  rwa [range_lookup] at h

theorem shuffle_result (p i t j inputs bags perms macs rows out)
    (lookup : bags[j]? = some rows)
    (ok : evalPlan p i ⟨t,.shuffle j⟩ inputs bags perms macs = .ok out) :
    out.Perm rows := by
  simp only [evalPlan,lookup] at ok
  change shuffleRows i rows perms = .ok out at ok
  unfold shuffleRows at ok
  split at ok
  · split at ok
    · rename_i valid
      cases ok
      exact permuted_rows (beq_iff_eq.mp valid)
    · cases ok
  · cases ok

end DanaCore

namespace DanaCore

theorem sorted_draw {n} (d : draws n) : d.val.mergeSort = List.range n := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
  · exact fun _ _ _ _ => Nat.le_antisymm
  · exact List.pairwise_mergeSort (le := fun x y => decide (x ≤ y))
      (by simp; exact fun _ _ _ => Nat.le_trans) (by simp; exact Nat.le_total) d.val |>.imp (by simp)
  · exact List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h)
  · exact (List.mergeSort_perm _ _).trans d.property

def drawRows (xs : Rows) (d : draws xs.length) := d.val.filterMap (fun i => xs[i]?)

theorem draw_success (i xs) (d : draws xs.length) :
    shuffleRows i xs [(i,xs.length,d.val)] = .ok (drawRows xs d) := by
  simp [shuffleRows,sorted_draw,drawRows]

theorem coupled_execution (L t i) (a b : Rows)
    (same : (a.map (visibleRow L t)).Perm (b.map (visibleRow L t))) :
    ∃ (forward : draws a.length → draws b.length) (backward : draws b.length → draws a.length),
      (∀ d, backward (forward d) = d) ∧ (∀ d, forward (backward d) = d) ∧
      ∀ d, ∃ x y,
        shuffleRows i a [(i,a.length,d.val)] = .ok x ∧
        shuffleRows i b [(i,b.length,(forward d).val)] = .ok y ∧
        x.map (visibleRow L t) = y.map (visibleRow L t) := by
  obtain ⟨f,g,left,right,eq⟩ := uniform_coupling L t a b same
  refine ⟨f,g,left,right,fun d => ⟨_,_,draw_success i a d,draw_success i b (f d),?_⟩⟩
  have h := congrArg (List.filterMap id) (eq d)
  simpa [drawRows,drawn,List.map_filterMap,List.filterMap_map,Function.comp_def] using h

end DanaCore
