import DanaCore.Contributors
import DanaCore.Shuffle

namespace DanaCore

def selected (xs ys : List α) := ∃ kept : List α, kept.Sublist xs ∧ kept.Perm ys

theorem first_sublist (key : α → List Value) (xs) : (firstPer key xs).Sublist xs := by
  induction xs using firstPer.induct key with
  | case1 => simp [firstPer]
  | case2 x xs ih =>
    simp at ih
    rw [firstPer]
    exact (ih.trans List.filter_sublist).cons_cons x

theorem selection_key {xs ys : Rows} (h : selected xs ys) (key)
    (unique : keyUnique key xs) : keyUnique key ys := by
  obtain ⟨_,sub,perm⟩ := h
  exact (perm.map key).nodup_iff.mp (unique.sublist (sub.map key))

theorem selection_size {xs ys : List α} (h : selected xs ys) : ys.length ≤ xs.length := by
  obtain ⟨_,sub,perm⟩ := h
  rw [← perm.length_eq]
  exact sub.length_le

theorem selection_mass {xs ys : List α} (h : selected xs ys) (u lineage) :
    multiplicity u lineage ys ≤ multiplicity u lineage xs := by
  obtain ⟨_,sub,perm⟩ := h
  have eq := perm_sum (perm.map fun x => (lineage x).count u)
  unfold multiplicity
  rw [← eq]
  exact subbag_bound u lineage sub

theorem lift_subset (f : α → β) {xs ys : List β} (sub : xs.Sublist ys)
    (zs : List α) (eq : zs.map f = ys) : ∃ ws : List α, ws.Sublist zs ∧ ws.map f = xs := by
  induction sub generalizing zs with
  | slnil => exact ⟨[],List.nil_sublist _,rfl⟩
  | cons _ _ ih =>
    cases zs with
    | nil => simp at eq
    | cons a zs =>
      obtain ⟨ws,h,ok⟩ := ih zs (List.cons.inj eq).2
      exact ⟨ws,h.cons a,ok⟩
  | cons_cons _ _ ih =>
    cases zs with
    | nil => simp at eq
    | cons a zs =>
      obtain ⟨ws,h,ok⟩ := ih zs (List.cons.inj eq).2
      exact ⟨a::ws,h.cons_cons a,by simp [ok,(List.cons.inj eq).1]⟩

theorem indexed_selection {xs ys : Rows} (h : selected xs ys) :
    ∃ out : List IndexedRow, selected xs.zipIdx out ∧ out.map Prod.fst = ys := by
  obtain ⟨_,sub,perm⟩ := h
  obtain ⟨ws,kept,eq⟩ := lift_subset Prod.fst sub xs.zipIdx (by simp)
  obtain ⟨out,order,values⟩ := lift_permutation Prod.fst perm ws eq
  exact ⟨out,⟨ws,kept,order⟩,values⟩

theorem existence_sublist (a b ns ys) (xs : Rows) (kind) (k : kind = Kind.semi ∨ kind = Kind.anti) :
    (xs.flatMap (joinRow kind a b ns ys)).Sublist xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons]
    rcases k with rfl|rfl <;> simp only [joinRow,joinPartners] <;> split
    · exact ih.cons x
    · exact ih.cons_cons x
    · exact ih.cons_cons x
    · exact ih.cons x

end DanaCore

namespace DanaCore

theorem where_sublist (names e xs ys) (ok : whereRows names e xs = .ok ys) : ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => rw [whereRows] at ok; cases ok; exact .slnil
  | cons x xs ih =>
    rw [whereRows] at ok
    split at ok
    · cases ok
    split at ok
    · cases ok
    rename_i rest tail
    cases ok
    split
    · exact (ih rest tail).cons_cons x
    · exact (ih rest tail).cons x

def selectionParent : Op → Option Nat
  | .where j _ | .rename j _ | .sort j _ | .limit j _ | .distinct j | .dedupe j _
  | .shuffle j | .declassify j .. | .join .semi j .. | .join .anti j .. => some j
  | _ => none

theorem selected_sublist {xs ys : List α} (h : ys.Sublist xs) : selected xs ys :=
  ⟨ys,h,.refl _⟩

theorem selected_perm {xs ys : List α} (h : ys.Perm xs) : selected xs ys :=
  ⟨xs,.refl _,h.symm⟩

theorem evaluated_selection (p i t op inputs bags perms macs j xs ys)
    (parent : selectionParent op = some j) (lookup : bags[j]? = some xs)
    (ok : evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys) : selected xs ys := by
  cases op <;> simp only [selectionParent] at parent <;> try contradiction
  case join k a b ns =>
    cases k <;> simp at parent <;> subst a
    all_goals
      cases hx : p.plans[j]? <;> cases hy : p.plans[b]? <;> cases hz : bags[b]? <;>
        simp only [evalPlan,lookup,hx,hy,hz] at ok <;> cases ok
      exact selected_sublist (existence_sublist _ _ _ _ _ _ (by simp))
  all_goals cases parent
  case shuffle => exact selected_perm (shuffle_result _ _ _ _ _ _ _ _ _ _ lookup ok)
  case rename => simp only [evalPlan,lookup] at ok; cases ok; exact selected_perm (.refl _)
  case declassify => simp only [evalPlan,lookup] at ok; cases ok; exact selected_perm (.refl _)
  case limit => simp only [evalPlan,lookup] at ok; cases ok; exact selected_sublist (List.take_sublist _ _)
  case distinct => simp only [evalPlan,lookup] at ok; cases ok; exact selected_sublist (first_sublist _ _)
  case dedupe ns =>
    cases h : p.plans[j]? <;> simp only [evalPlan,lookup,h] at ok <;> cases ok
    exact selected_sublist (first_sublist _ _)
  case sort os =>
    cases h : p.plans[j]? <;> simp only [evalPlan,lookup,h] at ok <;> cases ok
    exact selected_perm (List.mergeSort_perm _ _)
  case «where» e =>
    cases h : p.plans[j]? <;> simp only [evalPlan,lookup,h] at ok
    · cases ok
    · exact selected_sublist (where_sublist _ _ _ _ ok)

end DanaCore

namespace DanaCore

theorem selection_preservation (p i t op inputs bags perms macs j xs ys)
    (parent : selectionParent op = some j) (lookup : bags[j]? = some xs)
    (ok : evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys) :
    ys.length ≤ xs.length ∧
    (∀ key, keyUnique key xs → keyUnique key ys) ∧
    (∃ indexed : List IndexedRow, indexed.map Prod.fst = ys ∧
      ∀ u lineage, multiplicity u lineage indexed ≤ multiplicity u lineage xs.zipIdx) := by
  have h := evaluated_selection _ _ _ _ _ _ _ _ _ _ _ parent lookup ok
  obtain ⟨indexed,sub,values⟩ := indexed_selection h
  exact ⟨selection_size h,selection_key h,indexed,values,selection_mass sub⟩

end DanaCore
