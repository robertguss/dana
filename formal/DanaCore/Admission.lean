import DanaCore.Grain
import DanaCore.ExpressionSoundness

namespace DanaCore

def sourceKeys (s : Source) (rows : Rows) :=
  ∀ k ∈ s.keys, (rows.map (project s.ty.accepted.names k)).Nodup

theorem collected_keys (s db i good bad records result)
    (prior : sourceKeys s good)
    (ok : collectRows s db i good bad records = .ok result) : sourceKeys s result.1 := by
  induction records generalizing i good bad with
  | nil =>
    unfold collectRows at ok
    injection ok with ok
    subst result
    intro k hk
    have rev := ((List.reverse_perm good).map (project s.ty.accepted.names k)).nodup_iff.mpr (prior k hk)
    change (List.map _ (orderedRows s db good)).Nodup
    unfold orderedRows
    cases db
    · exact rev
    · exact ((List.mergeSort_perm _ _).map _).nodup_iff.mpr rev
  | cons r rs ih =>
    rw [collectRows] at ok
    split at ok
    · contradiction
    rename_i xs ys step
    apply ih _ _ _ _ ok
    unfold insertRow at step
    split at step
    · contradiction
    · split at step
      · contradiction
      split at step
      · cases step
      · cases step; exact prior
    · split at step
      · contradiction
      rename_i vs _ fresh
      cases step
      intro k hk
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,prior k hk⟩
      intro member
      obtain ⟨row,hrow,eq⟩ := List.mem_map.mp member
      exact fresh (List.any_eq_true.mpr ⟨k,hk,List.any_eq_true.mpr ⟨row,hrow,beq_iff_eq.mpr eq⟩⟩)

theorem admission_keys (s records result) (ok : admitRows s records = .ok result)
    (k) (hk : k ∈ s.keys) (i j : Fin result.1.length)
    (eq : project s.ty.accepted.names k result.1[i] = project s.ty.accepted.names k result.1[j]) :
    i = j := by
  have keys := collected_keys _ _ _ _ _ _ _ (by simp [sourceKeys]) ok
  exact indexed_unique (keys k hk) i j eq

end DanaCore

namespace DanaCore

def quarantineRow (r : List Value) (n : Nat) : Prop :=
  n > 0 ∧ (n : Int) < 2^63 ∧ ∃ col kind,
    r = [⟨⟨.int,false⟩,.int n⟩,textValue col,textValue kind]

def quarantineBelow (limit : Nat) (rows : Rows) : Prop :=
  (rows.map List.head?).Nodup ∧ ∀ r ∈ rows, ∃ n < limit, quarantineRow r n

theorem advance_bad {limit rows} (h : quarantineBelow limit rows) : quarantineBelow (limit+1) rows := by
  refine ⟨h.1,?_⟩
  intro r hr
  obtain ⟨n,lt,row⟩ := h.2 r hr
  exact ⟨n,by omega,row⟩

theorem append_bad {limit rows r} (h : quarantineBelow limit rows)
    (line : quarantineRow r limit) : quarantineBelow (limit+1) (r::rows) := by
  constructor
  · rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,h.1⟩
    intro member
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp member
    obtain ⟨n,lt,_,_,a,b,rfl⟩ := h.2 x hx
    obtain ⟨_,_,c,d,rfl⟩ := line
    simp at eq
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact ⟨limit,by omega,line⟩
    · exact (advance_bad h).2 x mem

theorem collected_bad (s db i good bad records result)
    (pos : 0 < i) (prior : quarantineBelow i bad)
    (ok : collectRows s db i good bad records = .ok result) :
    quarantineBelow (i+records.length) result.2 := by
  induction records generalizing i good bad with
  | nil =>
    rw [collectRows] at ok
    cases ok
    exact ⟨((List.reverse_perm bad).map List.head?).nodup_iff.mpr prior.1,
      fun r hr => prior.2 r (List.mem_reverse.mp hr)⟩
  | cons r rs ih =>
    rw [collectRows] at ok
    split at ok
    · cases ok
    rename_i xs ys step
    rw [List.length_cons,show i+(rs.length+1) = i+1+rs.length by omega]
    apply ih _ _ _ (by omega) _ ok
    unfold insertRow at step
    split at step
    · cases step
    · split at step
      · cases step
      split at step
      · cases step
      rename_i line bound
      cases step
      apply append_bad prior
      unfold intResult at bound
      split at bound
      · rename_i range
        cases bound
        simp only [Bool.and_eq_true,decide_eq_true_eq] at range
        exact ⟨pos,range.2,_,_,rfl⟩
      · cases bound
    · split at step
      · cases step
      · cases step; exact advance_bad prior

theorem quarantine_sound (s records result) (ok : admitRows s records = .ok result) :
    quarantineBelow (1+records.length) result.2 :=
  collected_bad s _ 1 [] [] records result (by decide) (by simp [quarantineBelow]) ok

end DanaCore

namespace DanaCore

def columnRow (cs : List Column) (vs : List Value) : Prop :=
  vs.length = cs.length ∧ ∀ pair ∈ cs.zip vs, valueAt pair.1.ty pair.2

theorem classified_row (s r vs) (ok : classify s r = .ok (.inr vs)) : columnRow s.columns vs := by
  cases r with
  | invalid => simp only [classify] at ok; split at ok <;> simp_all
               split at ok <;> cases ok
  | row xs =>
    rw [classify] at ok
    split at ok
    · cases ok
    rename_i len
    split at ok
    · cases ok
    rename_i found
    split at ok <;> cases ok
    refine ⟨by simpa using len,?_⟩
    intro pair hp
    have clear := List.find?_eq_none.mp found pair hp
    simp [valueAt] at clear ⊢
    exact ⟨clear.1.symm,clear.2⟩

theorem collected_rows (s db i good bad records result)
    (prior : ∀ x ∈ good, columnRow s.columns x)
    (ok : collectRows s db i good bad records = .ok result) :
    ∀ x ∈ result.1, columnRow s.columns x := by
  induction records generalizing i good bad with
  | nil =>
    rw [collectRows] at ok
    cases ok
    intro x hx
    apply prior x
    change x ∈ orderedRows s db good at hx
    unfold orderedRows at hx
    split at hx
    · exact List.mem_reverse.mp ((List.mergeSort_perm _ _).mem_iff.mp hx)
    · exact List.mem_reverse.mp hx
  | cons r rs ih =>
    rw [collectRows] at ok
    split at ok
    · cases ok
    rename_i xs ys step
    apply ih _ _ _ _ ok
    unfold insertRow at step
    split at step
    · cases step
    · split at step
      · cases step
      split at step
      · cases step
      · cases step; exact prior
    · rename_i vs valid
      split at step
      · cases step
      cases step
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact classified_row _ _ _ valid
      · exact prior x mem

theorem admission_rows (s records result) (ok : admitRows s records = .ok result) :
    ∀ x ∈ result.1, columnRow s.columns x :=
  collected_rows s _ 1 [] [] records result (by simp) ok

end DanaCore
