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
