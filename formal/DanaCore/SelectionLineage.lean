import DanaCore.ReductionLineage

namespace DanaCore

def passes (names : List String) (e : Expr) (x : List Value) :=
  match evalExpr (names.zip x) e with
  | .ok v => v.payload == Payload.bool true
  | .error _ => false

theorem where_exact {names e xs ys} (ok : whereRows names e xs = .ok ys) :
    xs.filter (passes names e) = ys := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [whereRows] at ok
    split at ok <;> try contradiction
    rename_i v h
    split at ok <;> try contradiction
    rename_i tail run
    cases ok
    simp [List.filter_cons,passes,h,ih run]

def selectedIndices (i : Nat) (op : Op) (t : TableTy) (rows : Rows) (perms : List Permutation) :=
  match op with
  | .where _ e => rows.zipIdx.filter (passes t.names e ∘ Prod.fst)
  | .limit _ n => rows.zipIdx.take n
  | .sort _ os => rows.zipIdx.mergeSort (fun x y => rowOrder t.names x.1 y.1 os != Ordering.gt)
  | .distinct _ => retainedIndices id rows
  | .dedupe _ ns => retainedIndices (project t.names ns) rows
  | .shuffle _ =>
    match perms.filter (fun (entry : Permutation) => entry.1 == i && entry.2.1 == rows.length) with
    | [(_,_,perm)] => perm.filterMap (fun k => rows.zipIdx[k]?)
    | _ => []
  | _ => rows.zipIdx

theorem indexed_shuffle (t : TableTy) {i rows perms ys} (ok : shuffleRows i rows perms = .ok ys) :
    let zs := selectedIndices i (.shuffle 0) t rows perms
    selected rows.zipIdx zs ∧ zs.map Prod.fst = ys := by
  unfold shuffleRows at ok
  simp only [selectedIndices]
  split at ok <;> try contradiction
  rename_i a b perm found
  rw [found]
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  refine ⟨selected_perm (permuted_rows (by simpa using beq_iff_eq.mp valid)),?_⟩
  rw [List.map_filterMap]
  have eq : rows.zipIdx.map Prod.fst = rows := by simp
  exact congrArg (fun f => perm.filterMap f) (funext fun k => by
    simpa only [List.getElem?_map] using congrArg (fun xs => xs[k]?) eq)

def simpleSelection : Op → Option Nat
  | .where j _ | .limit j _ | .sort j _ | .distinct j | .dedupe j _ | .shuffle j
  | .rename j _ | .declassify j .. => some j
  | _ => none

theorem exact_selection {p i t op inputs bags perms macs ys j q xs}
    (parent : simpleSelection op = some j) (plan : p.plans[j]? = some q)
    (lookup : bags[j]? = some xs)
    (ok : evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys) :
    let zs := selectedIndices i op q.ty xs perms
    selected xs.zipIdx zs ∧ zs.map Prod.fst = ys := by
  cases op <;> simp only [simpleSelection] at parent <;> try contradiction
  all_goals cases parent; simp only [evalPlan,plan,lookup] at ok
  case shuffle => exact indexed_shuffle q.ty ok
  case «where» e =>
    refine ⟨selected_sublist List.filter_sublist,?_⟩
    simpa [selectedIndices] using (List.filter_map (f := Prod.fst) (p := passes q.ty.names e) (l := xs.zipIdx)).symm.trans
      (by simpa using where_exact (names := q.ty.names) (e := e) (xs := xs) (ys := ys) ok)
  case sort os =>
    cases ok
    refine ⟨selected_perm (List.mergeSort_perm _ _),?_⟩
    simpa [selectedIndices] using List.map_mergeSort (l := xs.zipIdx) (f := Prod.fst)
      (s := fun x y => rowOrder q.ty.names x y os != Ordering.gt)
      (r := fun x y => rowOrder q.ty.names x.1 y.1 os != Ordering.gt) (by intros; rfl)
  case limit => cases ok; exact ⟨selected_sublist (List.take_sublist _ _),by simp [selectedIndices,List.map_take]⟩
  case distinct => cases ok; exact ⟨selected_sublist (first_sublist _ _),retained_rows _ _⟩
  case dedupe => cases ok; exact ⟨selected_sublist (first_sublist _ _),retained_rows _ _⟩
  all_goals cases ok; exact ⟨selected_perm (.refl _),by simp [selectedIndices]⟩

theorem selection_carries {g} {rows : List α} {lineage out} (valid : carries g rows lineage)
    (sub : selected rows out) : carries g out lineage := by
  refine ⟨?_,fun u => Nat.le_trans (selection_mass sub u lineage) (valid.2 u)⟩
  obtain ⟨_,kept,perm⟩ := sub
  intro x hx
  exact valid.1 x (kept.subset (perm.mem_iff.mpr hx))

end DanaCore
