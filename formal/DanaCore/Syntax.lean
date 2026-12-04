/-
  DanaCore/Syntax.lean
  Dana Core IR v1.0 — Sensitivity algebra, types, expressions, pure relational
  plans, policies, programs, and lossless compiler metadata.
-/

namespace DanaCore

abbrev Ident := String
abbrev Tag := String

def builtInTags : List Tag :=
  ["pii", "ferpa", "financial", "health", "secret", "untrusted"]

/-! ## Strict Total Order on Strings / Tags -/

/-- Lexicographic strict order on `List Char` by Unicode scalar value. -/
def charListLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | c1 :: r1, c2 :: r2 =>
    if c1.toNat < c2.toNat then true
    else if c2.toNat < c1.toNat then false
    else charListLt r1 r2

theorem charListLt_irrefl : ∀ (l : List Char), charListLt l l = false
  | [] => rfl
  | c :: cs => by
    simp only [charListLt, Nat.lt_irrefl, ↓reduceIte]
    exact charListLt_irrefl cs

theorem charListLt_trans :
    ∀ {l1 l2 l3 : List Char},
      charListLt l1 l2 = true → charListLt l2 l3 = true → charListLt l1 l3 = true
  | [], [], _ :: _, h12, _ => by simp [charListLt] at h12
  | [], _ :: _, [], _, h23 => by simp [charListLt] at h23
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h12, _ => by simp [charListLt] at h12
  | _ :: _, _ :: _, [], _, h23 => by simp [charListLt] at h23
  | c1 :: r1, c2 :: r2, c3 :: r3, h12, h23 => by
    simp only [charListLt] at h12 h23 ⊢
    by_cases h1 : c1.toNat < c2.toNat
    · simp only [h1, ↓reduceIte] at h12
      by_cases h2 : c2.toNat < c3.toNat
      · have h13 : c1.toNat < c3.toNat := Nat.lt_trans h1 h2
        simp [h13]
      · by_cases h2' : c3.toNat < c2.toNat
        · simp [h2, h2'] at h23
        · have heq23 : c2.toNat = c3.toNat := by omega
          have h13 : c1.toNat < c3.toNat := by omega
          simp [h13]
    · by_cases h1' : c2.toNat < c1.toNat
      · simp [h1, h1'] at h12
      · have heq12 : c1.toNat = c2.toNat := by omega
        simp only [h1, h1', ↓reduceIte] at h12
        by_cases h2 : c2.toNat < c3.toNat
        · have h13 : c1.toNat < c3.toNat := by omega
          simp [h13]
        · by_cases h2' : c3.toNat < c2.toNat
          · simp [h2, h2'] at h23
          · have heq23 : c2.toNat = c3.toNat := by omega
            have hn13 : ¬ (c1.toNat < c3.toNat) := by omega
            have hn31 : ¬ (c3.toNat < c1.toNat) := by omega
            simp only [h2, h2', ↓reduceIte] at h23
            simp only [hn13, hn31, ↓reduceIte]
            exact charListLt_trans h12 h23

private theorem char_eq_of_toNat_eq {c1 c2 : Char} (h : c1.toNat = c2.toNat) : c1 = c2 := by
  have h1 := Char.ofNat_toNat c1
  have h2 := Char.ofNat_toNat c2
  rw [← h1, ← h2, h]

theorem charListLt_trichotomy :
    ∀ (l1 l2 : List Char),
      charListLt l1 l2 = true ∨ l1 = l2 ∨ charListLt l2 l1 = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | c1 :: r1, c2 :: r2 => by
    simp only [charListLt]
    by_cases h1 : c1.toNat < c2.toNat
    · exact Or.inl (by simp [h1])
    · by_cases h2 : c2.toNat < c1.toNat
      · have hn1 : ¬ (c1.toNat < c2.toNat) := h1
        exact Or.inr (Or.inr (by simp [h2]))
      · have heq : c1.toNat = c2.toNat := by omega
        have hceq : c1 = c2 := char_eq_of_toNat_eq heq
        subst hceq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        rcases charListLt_trichotomy r1 r2 with hlt | rfl | hgt
        · exact Or.inl hlt
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hgt)

/-- Canonical strict total order on sensitivity tags. -/
def tagLt (a b : Tag) : Bool :=
  charListLt a.toList b.toList

theorem tagLt_irrefl (a : Tag) : tagLt a a = false :=
  charListLt_irrefl a.toList

theorem tagLt_trans {a b c : Tag} (h1 : tagLt a b = true) (h2 : tagLt b c = true) :
    tagLt a c = true :=
  charListLt_trans h1 h2

theorem tagLt_asymm {a b : Tag} (h : tagLt a b = true) : tagLt b a = false := by
  cases hba : tagLt b a with
  | false => rfl
  | true =>
    have haa := tagLt_trans h hba
    rw [tagLt_irrefl] at haa
    contradiction

theorem tagLt_ne {a b : Tag} (h : tagLt a b = true) : a ≠ b := by
  intro heq
  subst heq
  rw [tagLt_irrefl] at h
  contradiction

theorem tagLt_trichotomy (a b : Tag) :
    tagLt a b = true ∨ a = b ∨ tagLt b a = true := by
  rcases charListLt_trichotomy a.toList b.toList with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (String.ext heq))
  · exact Or.inr (Or.inr hgt)

/-! ## Canonical Sorted Unique `TagSet` & Semilattice Laws -/

/-- Canonical bounded join-semilattice of sensitivity tags `(Set(Tag), ∅, ∪, ⊆)`
    represented as a strictly sorted, duplicate-free list. -/
structure TagSet where
  elems  : List Tag
  sorted : elems.Pairwise (fun a b => tagLt a b = true)
  deriving DecidableEq

instance : Repr TagSet where
  reprPrec s n := reprPrec s.elems n

def insertTagList (t : Tag) : List Tag → List Tag
  | [] => [t]
  | x :: xs =>
    if tagLt t x then t :: x :: xs
    else if tagLt x t then x :: insertTagList t xs
    else x :: xs

theorem mem_insertTagList (y t : Tag) :
    ∀ (xs : List Tag), y ∈ insertTagList t xs ↔ y = t ∨ y ∈ xs
  | [] => by simp [insertTagList]
  | x :: xs => by
    simp only [insertTagList]
    by_cases h1 : tagLt t x = true
    · simp [h1]
    · by_cases h2 : tagLt x t = true
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, List.mem_cons, mem_insertTagList]
        constructor
        · rintro (rfl | rfl | hmem)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)
        · rintro (rfl | rfl | hmem)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)
      · have htx : t = x := by
          rcases tagLt_trichotomy t x with hlt | heq | hgt
          · exact absurd hlt h1
          · exact heq
          · exact absurd hgt h2
        subst htx
        simp only [tagLt_irrefl, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        constructor
        · rintro (rfl | hmem)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hmem)
        · rintro (rfl | rfl | hmem)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr hmem

theorem pairwise_insertTagList (t : Tag) :
    ∀ {xs : List Tag},
      xs.Pairwise (fun a b => tagLt a b = true) →
      (insertTagList t xs).Pairwise (fun a b => tagLt a b = true)
  | [], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | x :: xs, List.Pairwise.cons hx hxs => by
    simp only [insertTagList]
    by_cases h1 : tagLt t x = true
    · simp only [h1, ↓reduceIte]
      apply List.Pairwise.cons
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact h1
        · exact tagLt_trans h1 (hx y hy')
      · exact List.Pairwise.cons hx hxs
    · by_cases h2 : tagLt x t = true
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
        apply List.Pairwise.cons
        · intro y hy
          rw [mem_insertTagList] at hy
          rcases hy with rfl | hy'
          · exact h2
          · exact hx y hy'
        · exact pairwise_insertTagList t hxs
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
        exact List.Pairwise.cons hx hxs

theorem sorted_unique_ext :
    ∀ {l1 l2 : List Tag},
      l1.Pairwise (fun a b => tagLt a b = true) →
      l2.Pairwise (fun a b => tagLt a b = true) →
      (∀ t, t ∈ l1 ↔ t ∈ l2) →
      l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => by
    have hy : y ∈ ([] : List Tag) := (hmem y).mpr (List.Mem.head _)
    nomatch hy
  | x :: _, [], _, _, hmem => by
    have hx : x ∈ ([] : List Tag) := (hmem x).mp (List.Mem.head _)
    nomatch hx
  | x :: xs, y :: ys, List.Pairwise.cons hx hxs, List.Pairwise.cons hy hys, hmem => by
    have hx_in : x ∈ y :: ys := (hmem x).mp (List.Mem.head _)
    have hy_in : y ∈ x :: xs := (hmem y).mpr (List.Mem.head _)
    simp only [List.mem_cons] at hx_in hy_in
    have hxy : x = y := by
      rcases hx_in with rfl | hx_ys
      · rfl
      · rcases hy_in with rfl | hy_xs
        · rfl
        · exfalso
          have h1 := hy x hx_ys
          have h2 := hx y hy_xs
          have h3 := tagLt_trans h1 h2
          rw [tagLt_irrefl] at h3
          contradiction
    subst hxy
    congr 1
    apply sorted_unique_ext hxs hys
    intro t
    constructor
    · intro htxs
      have hne : t ≠ x := (tagLt_ne (hx t htxs)).symm
      have ht2 : t ∈ x :: ys := (hmem t).mp (List.Mem.tail _ htxs)
      simp only [List.mem_cons] at ht2
      rcases ht2 with rfl | htys
      · exact absurd rfl hne
      · exact htys
    · intro htys
      have hne : t ≠ x := (tagLt_ne (hy t htys)).symm
      have ht1 : t ∈ x :: xs := (hmem t).mpr (List.Mem.tail _ htys)
      simp only [List.mem_cons] at ht1
      rcases ht1 with rfl | htxs
      · exact absurd rfl hne
      · exact htxs

namespace TagSet

def empty : TagSet := ⟨[], List.Pairwise.nil⟩

instance : Inhabited TagSet := ⟨empty⟩

def isEmpty (s : TagSet) : Bool := s.elems.isEmpty

def mem (t : Tag) (s : TagSet) : Bool := decide (t ∈ s.elems)

def insert (t : Tag) (s : TagSet) : TagSet :=
  ⟨insertTagList t s.elems, pairwise_insertTagList t s.sorted⟩

def singleton (t : Tag) : TagSet := insert t empty

def ofList (ts : List Tag) : TagSet :=
  ts.foldr insert empty

def union (s1 s2 : TagSet) : TagSet :=
  s1.elems.foldr insert s2

def filterTags (p : Tag → Bool) (s : TagSet) : TagSet :=
  ⟨s.elems.filter p, s.sorted.filter p⟩

def remove (t : Tag) (s : TagSet) : TagSet :=
  s.filterTags (fun x => decide (x ≠ t))

def diff (s1 s2 : TagSet) : TagSet :=
  s1.filterTags (fun x => !s2.mem x)

def structurallyCleared (s clears : TagSet) : TagSet :=
  if s.mem "untrusted" then s.remove "untrusted" else s.diff clears

def inter (s1 s2 : TagSet) : TagSet :=
  s1.filterTags (fun x => s2.mem x)

def subset (s1 s2 : TagSet) : Bool :=
  s1.elems.all (fun x => s2.mem x)

theorem mem_iff (t : Tag) (s : TagSet) : s.mem t = true ↔ t ∈ s.elems :=
  decide_eq_true_iff

theorem ext {s1 s2 : TagSet} (h : ∀ t, s1.mem t = s2.mem t) : s1 = s2 := by
  cases s1 with
  | mk e1 p1 =>
    cases s2 with
    | mk e2 p2 =>
      congr 1
      apply sorted_unique_ext p1 p2
      intro t
      rw [← mem_iff t ⟨e1, p1⟩, ← mem_iff t ⟨e2, p2⟩, h t]

theorem ext_iff {s1 s2 : TagSet} : s1 = s2 ↔ ∀ t, s1.mem t = s2.mem t :=
  ⟨fun h _ => h ▸ rfl, ext⟩

@[simp] theorem mem_empty (t : Tag) : empty.mem t = false := rfl

theorem isEmpty_iff (s : TagSet) : s.isEmpty = true ↔ s = empty := by
  cases s with
  | mk elems sorted =>
    cases elems with
    | nil => simp [isEmpty, empty]
    | cons x xs =>
      simp only [isEmpty, List.isEmpty, Bool.false_eq_true, false_iff]
      intro h
      injection h with he
      contradiction

@[simp] theorem mem_insert (y t : Tag) (s : TagSet) :
    (s.insert t).mem y = (decide (y = t) || s.mem y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [mem_iff, insert, mem_insertTagList, Bool.or_eq_true, decide_eq_true_eq]

@[simp] theorem mem_singleton (y t : Tag) :
    (singleton t).mem y = decide (y = t) := by
  simp [singleton]

theorem mem_ofList (y : Tag) : ∀ (ts : List Tag), (ofList ts).mem y = decide (y ∈ ts)
  | [] => rfl
  | t :: ts => by
    change (insert t (ofList ts)).mem y = decide (y ∈ t :: ts)
    rw [mem_insert, mem_ofList y ts]
    by_cases h : y = t <;> simp [h]

@[simp] theorem mem_union (t : Tag) (s1 s2 : TagSet) :
    (s1.union s2).mem t = (s1.mem t || s2.mem t) := by
  unfold union
  have aux : ∀ (xs : List Tag), (xs.foldr insert s2).mem t = (decide (t ∈ xs) || s2.mem t) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldr_cons, mem_insert, ih, List.mem_cons]
      by_cases h : t = x <;> simp [h]
  rw [aux]
  rfl

@[simp] theorem mem_filterTags (p : Tag → Bool) (t : Tag) (s : TagSet) :
    (s.filterTags p).mem t = (s.mem t && p t) := by
  apply Bool.eq_iff_iff.mpr
  simp [mem_iff, filterTags, List.mem_filter]

@[simp] theorem mem_remove (y t : Tag) (s : TagSet) :
    (s.remove t).mem y = (s.mem y && decide (y ≠ t)) := by
  simp [remove]

@[simp] theorem mem_diff (t : Tag) (s1 s2 : TagSet) :
    (s1.diff s2).mem t = (s1.mem t && !s2.mem t) := by
  simp [diff]

@[simp] theorem mem_inter (t : Tag) (s1 s2 : TagSet) :
    (s1.inter s2).mem t = (s1.mem t && s2.mem t) := by
  simp [inter]

theorem subset_iff (s1 s2 : TagSet) :
    s1.subset s2 = true ↔ ∀ t, s1.mem t = true → s2.mem t = true := by
  unfold subset
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    exact h t ((mem_iff t s1).mp ht)
  · intro h t ht
    exact h t ((mem_iff t s1).mpr ht)

@[simp] theorem subset_refl (s : TagSet) : s.subset s = true :=
  (subset_iff s s).mpr (fun _ h => h)

@[simp] theorem empty_subset (s : TagSet) : empty.subset s = true :=
  (subset_iff empty s).mpr (fun _ h => by simp at h)

theorem subset_trans {a b c : TagSet} (h1 : a.subset b = true) (h2 : b.subset c = true) :
    a.subset c = true :=
  (subset_iff a c).mpr fun t ht =>
    (subset_iff b c).mp h2 t ((subset_iff a b).mp h1 t ht)

theorem subset_antisymm {a b : TagSet} (h1 : a.subset b = true) (h2 : b.subset a = true) :
    a = b := by
  apply ext
  intro t
  apply Bool.eq_iff_iff.mpr
  exact ⟨(subset_iff a b).mp h1 t, (subset_iff b a).mp h2 t⟩

@[simp] theorem union_comm (a b : TagSet) : a.union b = b.union a := by
  apply ext; intro t; simp [Bool.or_comm]

@[simp] theorem union_assoc (a b c : TagSet) : (a.union b).union c = a.union (b.union c) := by
  apply ext; intro t; simp only [mem_union]; cases a.mem t <;> cases b.mem t <;> cases c.mem t <;> rfl

@[simp] theorem union_idem (a : TagSet) : a.union a = a := by
  apply ext; intro t; simp

@[simp] theorem empty_union (a : TagSet) : empty.union a = a := by
  apply ext; intro t; simp

@[simp] theorem union_empty (a : TagSet) : a.union empty = a := by
  apply ext; intro t; simp

theorem subset_union_left (a b : TagSet) : a.subset (a.union b) = true :=
  (subset_iff a (a.union b)).mpr fun t ht => by simp [ht]

theorem subset_union_right (a b : TagSet) : b.subset (a.union b) = true :=
  (subset_iff b (a.union b)).mpr fun t ht => by simp [ht]

@[simp] theorem union_subset_iff (a b c : TagSet) :
    (a.union b).subset c = (a.subset c && b.subset c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, subset_iff, mem_union, Bool.or_eq_true]
  constructor
  · intro h
    exact ⟨fun t ht => h t (Or.inl ht), fun t ht => h t (Or.inr ht)⟩
  · rintro ⟨ha, hb⟩ t (ht | ht)
    · exact ha t ht
    · exact hb t ht

theorem diff_subset (a b : TagSet) : (a.diff b).subset a = true :=
  (subset_iff (a.diff b) a).mpr fun t ht => by
    simp only [mem_diff, Bool.and_eq_true] at ht
    exact ht.1

theorem remove_subset (t : Tag) (a : TagSet) : (a.remove t).subset a = true :=
  (subset_iff (a.remove t) a).mpr fun x hx => by
    simp only [mem_remove, Bool.and_eq_true] at hx
    exact hx.1

def unionList (ss : List TagSet) : TagSet :=
  ss.foldl union empty

theorem mem_unionList (t : Tag) (ss : List TagSet) :
    (unionList ss).mem t = ss.any (fun s => s.mem t) := by
  unfold unionList
  have aux : ∀ (acc : TagSet) (xs : List TagSet),
      (xs.foldl union acc).mem t = (acc.mem t || xs.any (fun s => s.mem t)) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons s rest ih =>
      simp only [List.foldl_cons, ih, mem_union, List.any_cons]
      cases acc.mem t <;> cases s.mem t <;> cases (rest.any fun s => s.mem t) <;> rfl
  rw [aux]
  simp

theorem subset_unionList_of_mem {s : TagSet} {ss : List TagSet} (h : s ∈ ss) :
    s.subset (unionList ss) = true := by
  rw [subset_iff]
  intro t ht
  rw [mem_unionList, List.any_eq_true]
  exact ⟨s, h, ht⟩

theorem unionList_subset_iff (ss : List TagSet) (L : TagSet) :
    (unionList ss).subset L = true ↔ ∀ s ∈ ss, s.subset L = true := by
  rw [subset_iff]
  constructor
  · intro h s hs
    exact subset_trans (subset_unionList_of_mem hs) ((subset_iff _ _).mpr h)
  · intro h t ht
    rw [mem_unionList, List.any_eq_true] at ht
    rcases ht with ⟨s, hs, hts⟩
    exact (subset_iff s L).mp (h s hs) t hts

end TagSet

/-! ## Column & Table Schema Metadata -/

inductive AggKind where
  | raw
  | groupKey
  | blending
  | nonBlending
  deriving DecidableEq, Repr, Inhabited

/-- Monomorphic scalar / cell types permitted inside `Table` columns. -/
inductive ScalarTy where
  | unit
  | bool
  | int
  | decimal
  | float
  | text
  | bytes
  | date
  | timestamp
  | duration
  | data (name : Ident)
  | option (inner : ScalarTy)
  deriving DecidableEq, Repr, Inhabited

structure ColSpec where
  name     : Ident
  ty       : ScalarTy
  tags     : TagSet := TagSet.empty
  bucketed : Bool := false
  aggKind  : AggKind := .raw
  deriving DecidableEq, Repr, Inhabited

structure TableTy where
  cols       : List ColSpec
  rowTags    : TagSet := TagSet.empty
  orderTags  : TagSet := TagSet.empty
  groupedBy  : Option (List Ident) := none
  summarized : Bool := false
  distinctBy : Option Ident := none
  deriving DecidableEq, Repr, Inhabited

def cellKeptTags (tags : TagSet) : TagSet :=
  tags.filterTags (fun t => t == "pii" || t == "secret")

def suppressSmallCellsCol (pc : TagSet) (byCols : List Ident) (c : ColSpec) : ColSpec :=
  let clear := byCols.contains c.name || c.bucketed
  { c with tags := if clear then (cellKeptTags c.tags).union pc else c.tags, aggKind := .raw }

def suppressSmallCellsCols (pc : TagSet) (byCols : List Ident) (cols : List ColSpec) : List ColSpec :=
  cols.map (suppressSmallCellsCol pc byCols)

namespace TableTy

def findCol? (tt : TableTy) (name : Ident) : Option ColSpec :=
  tt.cols.find? (fun c => c.name == name)

def colNames (tt : TableTy) : List Ident :=
  tt.cols.map ColSpec.name

def allColTags (tt : TableTy) : TagSet :=
  TagSet.unionList (tt.cols.map ColSpec.tags)

def totalTags (tt : TableTy) : TagSet :=
  (tt.rowTags.union tt.orderTags).union tt.allColTags

end TableTy

/-! ## Monomorphic Value & Capability Types (`Ty` and `LTy`) -/

inductive LocalHttpTarget where
  | pinned (authority : String)
  | named (name : Ident)
  deriving DecidableEq, Repr, Inhabited

namespace LocalHttpTarget
def policyKey : LocalHttpTarget → String
  | .pinned s | .named s => s
end LocalHttpTarget

inductive LocalSocketTarget where
  | pinned (path : String)
  | named (name : Ident)
  deriving DecidableEq, Repr, Inhabited

namespace LocalSocketTarget
def policyKey : LocalSocketTarget → String
  | .pinned s | .named s => s
end LocalSocketTarget

mutual
inductive Ty where
  -- Primitives
  | unit
  | bool
  | int
  | decimal
  | float
  | text
  | bytes
  -- Time
  | date
  | timestamp
  | duration
  -- Missing & Errors
  | option (inner : Ty)
  | result (okTy : Ty) (errTy : Ty)
  -- Collections & Records
  | tuple (elems : List LTy)
  | list (elem : LTy)
  | map (key : LTy) (val : LTy)
  | data (name : Ident)
  -- Tables
  | table (schema : TableTy)
  | dynamicTable (tags : TagSet)
  -- Reporting & Statistics
  | chart (tags : TagSet)
  | report (tags : TagSet)
  | profile (tags : TagSet)
  | linearModel
  | statTest
  -- Functions
  | fn (params : List LTy) (pc : TagSet) (ret : LTy)
  -- Capabilities (first-class, zero ambient authority)
  | args
  | clock
  | console (allows : TagSet)
  | readFiles
  | writeFiles (root : String) (allows : TagSet)
  | readDB (db : Ident)
  | writeTable (db : Ident) (tableName : Ident) (destCols : List ColSpec)
      (destRowTags : TagSet) (allows : TagSet)
  | rawReadDB (db : Ident)
  | httpsAllow (host : String) (allows : TagSet)
  | localHttpAllow (target : LocalHttpTarget) (allows : TagSet)
  | localSocketAllow (target : LocalSocketTarget) (allows : TagSet)
  | secret (name : String)
  | declassify (allows : TagSet)
  | s3Allow (target : String) (allows : TagSet)
  deriving Repr

inductive LTy where
  | mk (ty : Ty) (tags : TagSet)
  deriving Repr
end

instance : Inhabited Ty := ⟨.unit⟩
instance : Inhabited LTy := ⟨.mk .unit TagSet.empty⟩

namespace LTy
def ty : LTy → Ty | .mk t _ => t
def tags : LTy → TagSet | .mk _ s => s
end LTy

/-! ### Structural `DecidableEq` for `Ty` and `LTy` -/

mutual
def beqTy : Ty → Ty → Bool
  | .unit, .unit => true
  | .bool, .bool => true
  | .int, .int => true
  | .decimal, .decimal => true
  | .float, .float => true
  | .text, .text => true
  | .bytes, .bytes => true
  | .date, .date => true
  | .timestamp, .timestamp => true
  | .duration, .duration => true
  | .option a1, .option b1 => beqTy a1 b1
  | .result a1 a2, .result b1 b2 => beqTy a1 b1 && beqTy a2 b2
  | .tuple as1, .tuple bs1 => beqLTyList as1 bs1
  | .list a1, .list b1 => beqLTy a1 b1
  | .map ak av, .map bk bv => beqLTy ak bk && beqLTy av bv
  | .data a1, .data b1 => decide (a1 = b1)
  | .table a1, .table b1 => decide (a1 = b1)
  | .dynamicTable a1, .dynamicTable b1 => decide (a1 = b1)
  | .chart a1, .chart b1 => decide (a1 = b1)
  | .report a1, .report b1 => decide (a1 = b1)
  | .profile a1, .profile b1 => decide (a1 = b1)
  | .linearModel, .linearModel => true
  | .statTest, .statTest => true
  | .fn ap apc ar, .fn bp bpc br => beqLTyList ap bp && decide (apc = bpc) && beqLTy ar br
  | .args, .args => true
  | .clock, .clock => true
  | .console a1, .console b1 => decide (a1 = b1)
  | .readFiles, .readFiles => true
  | .writeFiles ar aa, .writeFiles br ba => decide (ar = br) && decide (aa = ba)
  | .readDB a1, .readDB b1 => decide (a1 = b1)
  | .writeTable adb atbl acols art aa, .writeTable bdb btbl bcols brt ba =>
    decide (adb = bdb) && decide (atbl = btbl) && decide (acols = bcols) &&
    decide (art = brt) && decide (aa = ba)
  | .rawReadDB a1, .rawReadDB b1 => decide (a1 = b1)
  | .httpsAllow ah aa, .httpsAllow bh ba => decide (ah = bh) && decide (aa = ba)
  | .localHttpAllow atgt aa, .localHttpAllow btgt ba => decide (atgt = btgt) && decide (aa = ba)
  | .s3Allow atgt aa, .s3Allow btgt ba => decide (atgt = btgt) && decide (aa = ba)
  | .localSocketAllow atgt aa, .localSocketAllow btgt ba => decide (atgt = btgt) && decide (aa = ba)
  | .secret a1, .secret b1 => decide (a1 = b1)
  | .declassify a1, .declassify b1 => decide (a1 = b1)
  | _, _ => false

def beqLTy : LTy → LTy → Bool
  | .mk aty atags, .mk bty btags => beqTy aty bty && decide (atags = btags)

def beqLTyList : List LTy → List LTy → Bool
  | [], [] => true
  | a :: as1, b :: bs1 => beqLTy a b && beqLTyList as1 bs1
  | _, _ => false
end

mutual
theorem beqTy_refl : ∀ (a : Ty), beqTy a a = true
  | .unit | .bool | .int | .decimal | .float | .text | .bytes
  | .date | .timestamp | .duration | .linearModel | .statTest
  | .args | .clock | .readFiles => rfl
  | .option a1 => beqTy_refl a1
  | .result a1 a2 => by simp [beqTy, beqTy_refl a1, beqTy_refl a2]
  | .tuple as1 => beqLTyList_refl as1
  | .list a1 => beqLTy_refl a1
  | .map ak av => by simp [beqTy, beqLTy_refl ak, beqLTy_refl av]
  | .data _ | .table _ | .dynamicTable _ | .chart _ | .report _ | .profile _
  | .console _ | .readDB _ | .rawReadDB _ | .secret _ | .declassify _ => by simp [beqTy]
  | .fn ap _ ar => by simp [beqTy, beqLTyList_refl ap, beqLTy_refl ar]
  | .writeFiles _ _ | .httpsAllow _ _ | .localHttpAllow _ _ | .localSocketAllow _ _ | .s3Allow _ _ => by simp [beqTy]
  | .writeTable _ _ _ _ _ => by simp [beqTy]

theorem beqLTy_refl : ∀ (a : LTy), beqLTy a a = true
  | .mk aty _ => by simp [beqLTy, beqTy_refl aty]

theorem beqLTyList_refl : ∀ (as1 : List LTy), beqLTyList as1 as1 = true
  | [] => rfl
  | a :: as1 => by simp [beqLTyList, beqLTy_refl a, beqLTyList_refl as1]
end

mutual
theorem beqTy_eq : ∀ {a b : Ty}, beqTy a b = true → a = b
  | .unit, .unit, _ => rfl
  | .bool, .bool, _ => rfl
  | .int, .int, _ => rfl
  | .decimal, .decimal, _ => rfl
  | .float, .float, _ => rfl
  | .text, .text, _ => rfl
  | .bytes, .bytes, _ => rfl
  | .date, .date, _ => rfl
  | .timestamp, .timestamp, _ => rfl
  | .duration, .duration, _ => rfl
  | .option a1, .option b1, h => congrArg Ty.option (beqTy_eq h)
  | .result a1 a2, .result b1 b2, h => by
    simp only [beqTy, Bool.and_eq_true] at h
    rw [beqTy_eq h.1, beqTy_eq h.2]
  | .tuple as1, .tuple bs1, h => congrArg Ty.tuple (beqLTyList_eq h)
  | .list a1, .list b1, h => congrArg Ty.list (beqLTy_eq h)
  | .map ak av, .map bk bv, h => by
    simp only [beqTy, Bool.and_eq_true] at h
    rw [beqLTy_eq h.1, beqLTy_eq h.2]
  | .data a1, .data b1, h => by simp [beqTy] at h; subst h; rfl
  | .table a1, .table b1, h => by simp [beqTy] at h; subst h; rfl
  | .dynamicTable a1, .dynamicTable b1, h => by simp [beqTy] at h; subst h; rfl
  | .chart a1, .chart b1, h => by simp [beqTy] at h; subst h; rfl
  | .report a1, .report b1, h => by simp [beqTy] at h; subst h; rfl
  | .profile a1, .profile b1, h => by simp [beqTy] at h; subst h; rfl
  | .linearModel, .linearModel, _ => rfl
  | .statTest, .statTest, _ => rfl
  | .fn ap apc ar, .fn bp bpc br, h => by
    simp only [beqTy, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [beqLTyList_eq h.1.1, h.1.2, beqLTy_eq h.2]
  | .args, .args, _ => rfl
  | .clock, .clock, _ => rfl
  | .console a1, .console b1, h => by simp [beqTy] at h; subst h; rfl
  | .readFiles, .readFiles, _ => rfl
  | .writeFiles ar aa, .writeFiles br ba, h => by
    simp [beqTy] at h; rw [h.1, h.2]
  | .readDB a1, .readDB b1, h => by simp [beqTy] at h; subst h; rfl
  | .writeTable adb atbl acols art aa, .writeTable bdb btbl bcols brt ba, h => by
    simp only [beqTy, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    rw [h1, h2, h3, h4, h5]
  | .rawReadDB a1, .rawReadDB b1, h => by simp [beqTy] at h; subst h; rfl
  | .httpsAllow ah aa, .httpsAllow bh ba, h => by
    simp [beqTy] at h; rw [h.1, h.2]
  | .localHttpAllow atgt aa, .localHttpAllow btgt ba, h => by
    simp [beqTy] at h; rw [h.1, h.2]
  | .s3Allow atgt aa, .s3Allow btgt ba, h => by
    simp [beqTy] at h; rw [h.1, h.2]
  | .localSocketAllow atgt aa, .localSocketAllow btgt ba, h => by
    simp [beqTy] at h; rw [h.1, h.2]
  | .secret a1, .secret b1, h => by simp [beqTy] at h; subst h; rfl
  | .declassify a1, .declassify b1, h => by simp [beqTy] at h; subst h; rfl

theorem beqLTy_eq : ∀ {a b : LTy}, beqLTy a b = true → a = b
  | .mk aty atags, .mk bty btags, h => by
    simp only [beqLTy, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [beqTy_eq h.1, h.2]

theorem beqLTyList_eq : ∀ {as1 bs1 : List LTy}, beqLTyList as1 bs1 = true → as1 = bs1
  | [], [], _ => rfl
  | a :: as1, b :: bs1, h => by
    simp only [beqLTyList, Bool.and_eq_true] at h
    rw [beqLTy_eq h.1, beqLTyList_eq h.2]
end

instance : DecidableEq Ty := fun a b =>
  if h : beqTy a b = true then isTrue (beqTy_eq h)
  else isFalse (fun heq => h (heq ▸ beqTy_refl a))

instance : DecidableEq LTy := fun a b =>
  if h : beqLTy a b = true then isTrue (beqLTy_eq h)
  else isFalse (fun heq => h (heq ▸ beqLTy_refl a))

/-! ### Conversions & Tag Helpers on `Ty` and `LTy` -/

def ScalarTy.toTy : ScalarTy → Ty
  | .unit => .unit
  | .bool => .bool
  | .int => .int
  | .decimal => .decimal
  | .float => .float
  | .text => .text
  | .bytes => .bytes
  | .date => .date
  | .timestamp => .timestamp
  | .duration => .duration
  | .data n => .data n
  | .option inner => .option inner.toTy

def Ty.toScalarTy? : Ty → Option ScalarTy
  | .unit => some .unit
  | .bool => some .bool
  | .int => some .int
  | .decimal => some .decimal
  | .float => some .float
  | .text => some .text
  | .bytes => some .bytes
  | .date => some .date
  | .timestamp => some .timestamp
  | .duration => some .duration
  | .data n => some (.data n)
  | .option inner => (inner.toScalarTy?).map ScalarTy.option
  | _ => none

@[simp] theorem ScalarTy.toScalarTy?_toTy : ∀ (s : ScalarTy), s.toTy.toScalarTy? = some s
  | .unit | .bool | .int | .decimal | .float | .text | .bytes
  | .date | .timestamp | .duration | .data _ => rfl
  | .option inner => by simp [ScalarTy.toTy, Ty.toScalarTy?, ScalarTy.toScalarTy?_toTy inner]

theorem Ty.toScalarTy?_some_imp : ∀ {t : Ty} {s : ScalarTy}, t.toScalarTy? = some s → s.toTy = t
  | .unit, _, h => by injection h with h'; subst h'; rfl
  | .bool, _, h => by injection h with h'; subst h'; rfl
  | .int, _, h => by injection h with h'; subst h'; rfl
  | .decimal, _, h => by injection h with h'; subst h'; rfl
  | .float, _, h => by injection h with h'; subst h'; rfl
  | .text, _, h => by injection h with h'; subst h'; rfl
  | .bytes, _, h => by injection h with h'; subst h'; rfl
  | .date, _, h => by injection h with h'; subst h'; rfl
  | .timestamp, _, h => by injection h with h'; subst h'; rfl
  | .duration, _, h => by injection h with h'; subst h'; rfl
  | .data _, _, h => by injection h with h'; subst h'; rfl
  | .option inner, s, h => by
    cases hInner : inner.toScalarTy? with
    | none => simp [Ty.toScalarTy?, hInner] at h
    | some sInner =>
      simp only [Ty.toScalarTy?, hInner, Option.map_some, Option.some.injEq] at h
      subst h
      simp [ScalarTy.toTy, Ty.toScalarTy?_some_imp hInner]

mutual
/-- Union of all sensitivity tags appearing anywhere inside `Ty` (including nested
    tuple/list/map elements and table columns/rowTags/orderTags). -/
def Ty.allTags : Ty → TagSet
  | .unit | .bool | .int | .decimal | .float | .text | .bytes => TagSet.empty
  | .date | .timestamp | .duration => TagSet.empty
  | .option inner => inner.allTags
  | .result okTy errTy => okTy.allTags.union errTy.allTags
  | .tuple elems => LTy.allTagsList elems
  | .list elem => elem.allTags
  | .map k v => k.allTags.union v.allTags
  | .data _ => TagSet.empty
  | .table tt => tt.totalTags
  | .dynamicTable ts => ts
  | .chart ts => ts
  | .report ts => ts
  | .profile ts => ts
  | .linearModel | .statTest => TagSet.empty
  | .fn params pc ret => (LTy.allTagsList params).union (pc.union ret.allTags)
  | .args | .clock | .readFiles | .readDB _ | .rawReadDB _ => TagSet.empty
  | .secret _ => TagSet.singleton "secret"
  | .console allows => allows
  | .writeFiles _ allows => allows
  | .writeTable _ _ _ _ allows => allows
  | .httpsAllow _ allows => allows
  | .localHttpAllow _ allows => allows
  | .s3Allow _ allows => allows
  | .localSocketAllow _ allows => allows
  | .declassify allows => allows

def LTy.allTags : LTy → TagSet
  | .mk ty ts => ty.allTags.union ts

def LTy.allTagsList : List LTy → TagSet
  | [] => TagSet.empty
  | l :: ls => l.allTags.union (LTy.allTagsList ls)
end

/-- Add outer control-flow / taint tags to an `LTy`. -/
def LTy.addTags (extra : TagSet) : LTy → LTy
  | .mk ty ts => .mk ty (ts.union extra)

/-- Effective top-level sensitivity tags of a value of type `LTy` when emitted or inspected. -/
def LTy.effectiveTags : LTy → TagSet
  | .mk (.table tt) ts => tt.totalTags.union ts
  | .mk (.dynamicTable dt) ts => dt.union ts
  | .mk (.chart ct) ts => ct.union ts
  | .mk (.report rt) ts => rt.union ts
  | .mk (.profile pt) ts => pt.union ts
  | .mk (.secret _) ts => (TagSet.singleton "secret").union ts
  | .mk ty ts => ty.allTags.union ts

mutual
def hasCapOrFnTy : Ty → Bool
  | .option inner => hasCapOrFnTy inner
  | .result okTy errTy => hasCapOrFnTy okTy || hasCapOrFnTy errTy
  | .tuple elems => hasCapOrFnLTyList elems
  | .list elem => hasCapOrFnLTy elem
  | .map k v => hasCapOrFnLTy k || hasCapOrFnLTy v
  | .fn _ _ _
  | .args | .clock | .console _ | .readFiles | .writeFiles _ _
  | .readDB _ | .writeTable _ _ _ _ _ | .rawReadDB _
  | .httpsAllow _ _ | .localHttpAllow _ _ | .localSocketAllow _ _ | .s3Allow _ _
  | .secret _ | .declassify _ => true
  | _ => false

def hasCapOrFnLTy : LTy → Bool
  | .mk ty _ => hasCapOrFnTy ty

def hasCapOrFnLTyList : List LTy → Bool
  | [] => false
  | l :: ls => hasCapOrFnLTy l || hasCapOrFnLTyList ls
end

def stripTagsFromColSpec (clear : TagSet) (c : ColSpec) : ColSpec :=
  { c with tags := c.tags.diff clear }

def stripTagsFromTableTy (clear : TagSet) (tt : TableTy) : TableTy :=
  { tt with
    cols := tt.cols.map (stripTagsFromColSpec clear)
    rowTags := tt.rowTags.diff clear
    orderTags := tt.orderTags.diff clear }

mutual
def stripTagsFromTy (clear : TagSet) : Ty → Ty
  | .option inner => .option (stripTagsFromTy clear inner)
  | .result okTy errTy => .result (stripTagsFromTy clear okTy) (stripTagsFromTy clear errTy)
  | .tuple elems => .tuple (stripTagsFromLTyList clear elems)
  | .list elem => .list (stripTagsFromLTy clear elem)
  | .map k v => .map (stripTagsFromLTy clear k) (stripTagsFromLTy clear v)
  | .table tt => .table (stripTagsFromTableTy clear tt)
  | .dynamicTable ts => .dynamicTable (ts.diff clear)
  | .chart ts => .chart (ts.diff clear)
  | .report ts => .report (ts.diff clear)
  | .profile ts => .profile (ts.diff clear)
  | t => t

def stripTagsFromLTy (clear : TagSet) : LTy → LTy
  | .mk ty ts => .mk (stripTagsFromTy clear ty) (ts.diff clear)

def stripTagsFromLTyList (clear : TagSet) : List LTy → List LTy
  | [] => []
  | l :: ls => stripTagsFromLTy clear l :: stripTagsFromLTyList clear ls
end

def ScalarTy.dataNames : ScalarTy → List Ident
  | .data n => [n]
  | .option inner => inner.dataNames
  | _ => []

def TableTy.dataNames (tt : TableTy) : List Ident :=
  tt.cols.flatMap (fun c => c.ty.dataNames)

mutual
def tyDataNames : Ty → List Ident
  | .option inner => tyDataNames inner
  | .result okTy errTy => tyDataNames okTy ++ tyDataNames errTy
  | .tuple elems => ltyListDataNames elems
  | .list elem => ltyDataNames elem
  | .map k v => ltyDataNames k ++ ltyDataNames v
  | .data n => [n]
  | .table tt => tt.dataNames
  | .fn params _ ret => ltyListDataNames params ++ ltyDataNames ret
  | _ => []

def ltyDataNames : LTy → List Ident
  | .mk ty _ => tyDataNames ty

def ltyListDataNames : List LTy → List Ident
  | [] => []
  | l :: ls => ltyDataNames l ++ ltyListDataNames ls
end

def colSpecTagSubtype (c1 c2 : ColSpec) : Bool :=
  decide (c1.name = c2.name) &&
  decide (c1.ty = c2.ty) &&
  decide (c1.bucketed = c2.bucketed) &&
  decide (c1.aggKind = c2.aggKind) &&
  c1.tags.subset c2.tags

def tableTyTagSubtype (t1 t2 : TableTy) : Bool :=
  decide (t1.cols.length = t2.cols.length) &&
  (List.zip t1.cols t2.cols).all (fun (c1, c2) => colSpecTagSubtype c1 c2) &&
  t1.rowTags.subset t2.rowTags &&
  t1.orderTags.subset t2.orderTags &&
  decide (t1.groupedBy = t2.groupedBy) &&
  decide (t1.summarized = t2.summarized) &&
  decide (t1.distinctBy = t2.distinctBy) &&
  !t2.summarized &&
  t2.cols.all (fun c => decide (c.aggKind != .groupKey) || c.tags.subset t2.rowTags)

mutual
def tyTagSubtype : Ty → Ty → Bool
  | .unit, .unit => true
  | .bool, .bool => true
  | .int, .int => true
  | .decimal, .decimal => true
  | .float, .float => true
  | .text, .text => true
  | .bytes, .bytes => true
  | .date, .date => true
  | .timestamp, .timestamp => true
  | .duration, .duration => true
  | .linearModel, .linearModel => true
  | .statTest, .statTest => true
  | .data a1, .data b1 => decide (a1 = b1)
  | .option a1, .option b1 => tyTagSubtype a1 b1
  | .result ok1 err1, .result ok2 err2 => tyTagSubtype ok1 ok2 && tyTagSubtype err1 err2
  | .tuple as1, .tuple bs1 => ltyListTagSubtype as1 bs1
  | .list a1, .list b1 => ltyTagSubtype a1 b1
  | .map ak av, .map bk bv => ltyTagSubtype ak bk && ltyTagSubtype av bv
  | .table t1, .table t2 => tableTyTagSubtype t1 t2
  | .dynamicTable a1, .dynamicTable b1 => a1.subset b1
  | .chart a1, .chart b1 => a1.subset b1
  | .report a1, .report b1 => a1.subset b1
  | .profile a1, .profile b1 => a1.subset b1
  | _, _ => false

def ltyTagSubtype : LTy → LTy → Bool
  | .mk aty atags, .mk bty btags => tyTagSubtype aty bty && atags.subset btags

def ltyListTagSubtype : List LTy → List LTy → Bool
  | [], [] => true
  | a :: as1, b :: bs1 => ltyTagSubtype a b && ltyListTagSubtype as1 bs1
  | _, _ => false
end

/-! ## Numeric Bounds, IEEE-754 Float64 Bits & Literals -/

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def decScale : Int := 1000000000000000000
def decMax : Int := (2 ^ 127 : Int) - 1
def decMin : Int := -((2 ^ 127 : Int) - 1)

def inInt64Range (n : Int) : Bool :=
  decide (int64Min ≤ n ∧ n ≤ int64Max)

def inDecimalRange (d : Int) : Bool :=
  decide (decMin ≤ d ∧ d ≤ decMax)

/-- IEEE-754 binary64 bit pattern with transparent kernel equality. -/
structure Float64 where
  bits : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace Float64
def zero : Float64 := ⟨0⟩
def canonicalNaNBits : UInt64 := 0x7ff8000000000000
def canonicalNaN : Float64 := ⟨canonicalNaNBits⟩
def isNaN (f : Float64) : Bool :=
  let exp := (f.bits >>> 52) &&& 0x7FF
  let mant := f.bits &&& 0x000FFFFFFFFFFFFF
  exp == 0x7FF && mant != 0
end Float64

inductive Literal where
  | unit
  | bool (b : Bool)
  | int (n : Int)
  | decimal (scaled : Int)
  | float (f : Float64)
  | text (s : String)
  | bytes (bs : List UInt8)
  | date (days : Int)
  | timestamp (micros : Int)
  | duration (micros : Int)
  | noneLit (inner : Ty)
  deriving DecidableEq, Repr, Inhabited

/-! ## Pure Primitives (`PrimOp`), Host Operations (`HostOp`), and Bug Kinds -/

inductive ChartKind where
  | bar
  | line
  | scatter
  | histogram
  | heatmap
  deriving DecidableEq, Repr, Inhabited

inductive OutlierMethod where
  | zScore
  | iqr
  deriving DecidableEq, Repr, Inhabited

inductive ScalarStdlibOp where
  | textSplit
  | textLines
  | textReplace
  | textIndexOf
  | textPadLeft
  | textPadRight
  | jsonInt
  | jsonDecimal
  | jsonFloat
  | jsonBool
  | dateParse
  | dateFormat
  | dateMonth
  | dateDay
  | dateAddDuration
  | dateDiff
  | timestampParse
  | timestampFormat
  | timestampEpochSeconds
  deriving DecidableEq, Repr, Inhabited

inductive ExtPrimOp where
  | mapSize
  | mapHas
  | mapKeys
  | mapValues
  | mapInsert
  | mapRemove
  | mapMerge
  | mapEntries
  | listReverse
  | listSlice
  | listSort
  -- Float scalar arithmetic & math
  | mathSqrt
  | mathPow
  | mathExp
  | mathLn
  | mathLog10
  | addFloat
  | subFloat
  | mulFloat
  | divFloat
  | negFloat
  | absFloat
  | absDecimal
  | absInt
  | roundFloat
  | roundFloatEven
  | roundDecimal
  | roundDecimalEven
  | ceilFloat
  | floorFloat
  | truncFloat
  | ceilDecimal
  | floorDecimal
  | truncDecimal
  | intToFloat
  | decToFloat
  -- Formatting / string interpolation conversions
  | valToText
  -- Text transforms & predicates
  | lowerText
  | upperText
  | textLen
  | sliceText
  | startsWithText
  | endsWithText
  | regexMatch
  | regexExtract
  | regexReplace
  | jsonGet
  | scalarStdlib (op : ScalarStdlibOp)
  -- Safe text parsing (Text -> T?)
  | tryParseDate
  | tryParseInt
  | tryParseDecimal
  | tryParseFloat
  -- Membership & variant predicates
  | inList
  | isVariant (ctorName : Ident)
  -- Numeric clamping & step rounding
  | clampInt
  | clampFloat
  | clampDecimal
  | roundToFloat
  | roundToFloatEven
  -- Temporal ops
  | dateTruncUnit (unit : String)
  | dateTruncDuration
  | monthsBetween
  | inTz
  | dateInTz
  | addDays
  | daysBetween
  | dateYear
  | atMidnightInTz
  | makeDuration
  -- Collection & table helpers
  | listFirst
  | listFirstBang
  | tableEmpty
  | tableFirstBang (rowType : Ident)
  | tableRowsToList (rowType : Ident)
  | tableColSum (col : Ident)
  | tableColMean (col : Ident)
  | tableColStddev (col : Ident)
  | tableBuildDynamic (schema : TableTy)
  | tableCoerce (schema : TableTy)
  | recordField (typeName : Ident) (fieldName : Ident) (fieldIdx : Nat)
  -- Extended statistics, privacy-aware profile, charts, optional sub, table eq, JSON/CSV, reports
  | statsWelchTTest (col : Ident)
  | statsCorrSpearman (colX : Ident) (colY : Ident)
  | linearModelPredict
  | statsChiSquareIndependence (colX : Ident) (colY : Ident)
  | statsChiSquareGof (observed : Ident) (expected : Ident)
  | statsOutliers (col : Ident) (method : OutlierMethod) (flagCol : Ident) (flagTags : TagSet)
  | tableProfileEx (rowTags : TagSet) (colTags : List (Ident × TagSet))
  | chartMakeEx (kind : ChartKind) (xCol : Option Ident) (yCol : Option Ident)
      (colorCol : Option Ident) (valueCol : Option Ident)
      (hasTitleExpr : Bool) (hasTrendlineExpr : Bool) (hasBinsExpr : Bool)
  | optSubInt
  | optSubDec
  | optSubFloat
  | tableEq
  | formatCsv
  | jsonEncode (rowFields : Option (List Ident))
  | listJoin
  | promiseAll
  | reportAddHeading (level : Nat)
  | reportAddMarkdown
  | reportAddKpiRow
  | reportAddCallout (kind : String)
  | reportAddProfile
  | reportAddTabs
  deriving DecidableEq, Repr

inductive PrimOp where
  -- Unified Option & Result
  | someVal (inner : Ty)
  | isSome
  | isNone
  | unwrapOr
  | unwrapBang
  | okVal (errTy : Ty)
  | errVal (okTy : Ty)
  -- Checked Int64 arithmetic
  | addInt
  | subInt
  | mulInt
  | divInt
  | modInt
  | negInt
  -- Checked fixed-point Decimal arithmetic (10^-18 scale)
  | addDec
  | subDec
  | mulDec
  | divDec
  | negDec
  | intToDec
  | boolToDec
  -- Comparisons & Boolean logic
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | notBool
  | andBool
  | orBool
  -- Text & Time operations
  | concatText
  | trimText
  | lowerAsciiText
  | containsText
  | emptyText
  | intToText
  | decToText
  | dateTruncMonth
  | addDuration
  | diffTimestamp
  -- Collections (List & Map)
  | listLit (elemLTy : LTy)
  | listLen
  | listEmpty
  | listAppend
  | listConcat
  | mapLit (keyLTy : LTy) (valLTy : LTy)
  | mapGet
  -- Pure Table inspection, Profiling, Stats, Charts & Reports
  | tableCount
  | tableConcat (schema : TableTy)
  | tableProfile
  | statsCorr (colX : Ident) (colY : Ident)
  | statsLinReg (colX : Ident) (colY : Ident)
  | statsTTest (colX : Ident) (colY : Ident)
  | chartMake (kind : ChartKind) (cols : List Ident) (title : String)
  | reportNew
  | reportAddSummary
  | reportAddChart
  | reportAddTable
  -- Core IR v1.0 first-class primitives & extensions
  | upcastLTy (target : LTy)
  | assertCond (message : String)
  | promiseUnique (cols : List Ident)
  | listNth
  | ext (op : ExtPrimOp)
  deriving DecidableEq, Repr

inductive WritePrivateTarget where
  | writeFile
  | writeReportHtml
  | writeParquet
  | writeArrow
  | writeXlsx
  deriving DecidableEq, Repr, Inhabited

inductive ExtHostOp where
  | writePrivate (target : WritePrivateTarget)
  | fakeClock
  | fakeArgsOf
  | argsFirst
  | fakeFilesInMemory
  | fakeWriteFiles (root : String) (allows : TagSet)
  | fakeFilesMakeWriter (root : String) (allows : TagSet)
  | fakeWriteFilesMap
  | fakeWriteFilesPaths
  | fakeDbInMemory (db : Ident) (tableNames : List Ident)
  | fakeWriteTable (db : Ident) (table : Ident) (destCols : List ColSpec)
      (destRowTags : TagSet) (allows : TagSet)
  | fakeWriteTableUpsertCount
  | fakeWriteTableRowCount
  | fakeConsoleLines
  | fakeConsoleErrors
  | fakeConsoleTables
  | consolePrintDynamicTable
  | consolePrintChart
  | consolePrintProfile
  | readJsonl (schema : Ident)
  | openSqlite
  | readCsvEx (schema : Ident) (errorOnBadRows : Bool) (coerceIntegralFloats : Bool)
      (requireVerified : Bool)
  | readParquetVerified (schema : Ident)
  | readXlsx (schema : Ident) (sheet : Option String)
  | writeCsv
  | writeJsonl
  | writeReportMarkdown
  | writeChartSvg
  | writeTableUpsert (keyCol : Ident) (allows : TagSet)
  | rawSqlQuery (db : Ident) (sql : String) (outSchema : TableTy)
  | fakeHttps (host : String) (allows : TagSet)
  | fakeHttpsRequests
  | fakeHttpsBodies
  | httpsGetJsonEx
  | httpsPostJson
  | httpsPutJson
  | fakeLocalHttp (target : LocalHttpTarget) (allows : TagSet)
  | fakeLocalSocket (target : LocalSocketTarget) (allows : TagSet)
  | fakeLocalHttpRequests
  | fakeLocalHttpBodies
  | fakeLocalSocketRequests
  | fakeLocalSocketBodies
  | localHttpGetJson
  | localHttpPostJson
  | localHttpPutJson
  | localHttpDeleteJson
  | localSocketGetJson
  | localSocketPostJson
  | localSocketPutJson
  | localSocketDeleteJson
  | jsonParseTable (schema : Ident)
  | jsonHas
  | jsonBoolAt
  | jsonTextAt
  | jsonIntAt
  | rebindFakeSecret (name : String)
  | rebindFakeHttps (host : String) (allows : TagSet)
  | rebindFakeLocalHttp (target : LocalHttpTarget) (allows : TagSet)
  | rebindFakeLocalSocket (target : LocalSocketTarget) (allows : TagSet)
  | fakeS3 (target : String) (allows : TagSet)
  | s3List
  | s3ReadParquet (table : TableTy)
  deriving DecidableEq, Repr

inductive HostOp where
  -- Real / Polymorphic-handle capability operations
  | argsGet
  | clockNow
  | consolePrint
  | consoleError
  | consolePrintTable
  | readCsv (schema : Ident)
  | writeFile
  | writeReportHtml
  | writeTable
  | declassifyApprove (clearTags : TagSet)
  -- Documented `outside` host boundary operations (binary codecs & live wire protocols)
  | rawSqlQuery (db : Ident) (outSchema : TableTy)
  | httpsGetJson
  | readParquet (schema : TableTy)
  | readArrow (schema : TableTy)
  | writeParquet
  | writeArrow
  | writeXlsx
  -- Spec-only (`test` / `example` / `promise`) fake capability constructors
  | fakeConsole (allows : TagSet)
  | fakeFiles (allows : TagSet)
  | fakeDB (db : Ident)
  | fakeHttps (host : String) (allows : TagSet)
  | fakeSecret (name : String)
  -- Core IR v1.0 host extensions
  | ext (op : ExtHostOp)
  deriving DecidableEq, Repr

inductive BugKind where
  | intOverflow
  | decimalOverflow
  | divByZero
  | unwrapNone
  | boundsOutOfRange
  | joinCardinality
  | promiseViolation
  | schemaConstraint
  | exportGateDenied
  | outsideBoundary
  | userStop
  deriving DecidableEq, Repr, Inhabited

/-! ## Pure Relational Plan Sub-Calculus (`RowExpr`, `Plan`) & Expressions (`Expr`) -/

inductive SortDir where
  | asc
  | desc
  deriving DecidableEq, Repr, Inhabited

inductive JoinKind where
  | innerOne
  | innerManyToOne
  | innerMany
  | leftOne
  | leftManyToOne
  | leftMany
  | semi
  | anti
  deriving DecidableEq, Repr, Inhabited

inductive JoinOn where
  | sameKeys (keys : List Ident)
  | pairs (keys : List (Ident × Ident))
  deriving DecidableEq, Repr, Inhabited

inductive AggOp where
  -- Blending aggregates (cleared by `SuppressSmallGroups` when k >= min_group_size)
  | count
  | countIf
  | countDistinct
  | sum
  | mean
  | stddev
  | variance
  -- Non-blending single-record / order-statistic aggregates (NEVER cleared by `SuppressSmallGroups`)
  | median
  | percentile (p : Float64)
  | min
  | max
  | first
  | last
  | stringAgg (sep : String)
  | argExtremum (byCol : Ident) (dir : SortDir)
  deriving DecidableEq, Repr, Inhabited

namespace AggOp
def isBlending : AggOp → Bool
  | .count | .countIf | .countDistinct | .sum | .mean
  | .stddev | .variance => true
  | .median | .percentile _ | .min | .max | .first | .last | .stringAgg _ | .argExtremum _ _ => false

def isOrderSensitive : AggOp → Bool
  | .first | .last | .stringAgg _ | .argExtremum _ _ => true
  | _ => false
end AggOp

inductive SuppressMode where
  | drop
  | maskComplementary
  deriving DecidableEq, Repr, Inhabited

/-- Pure scalar expression language inside relational operators (`Filter`, `Derive`,
    `Summarize`, `Window`). Strictly free of I/O and capabilities. -/
inductive RowExpr where
  | lit (v : Literal)
  | col (name : Ident)
  | outerVar (name : Ident)
  | constRef (name : Ident)
  | prim (op : PrimOp) (args : List RowExpr)
  | ifE (cond : RowExpr) (thenBr : RowExpr) (elseBr : RowExpr)
  | coalesce (optExpr : RowExpr) (defaultExpr : RowExpr)
  | callPure (fnName : Ident) (args : List RowExpr)
  deriving BEq, Repr, Inhabited

structure AggItem where
  name : Ident
  op   : AggOp
  arg  : Option RowExpr
  deriving BEq, Repr, Inhabited

inductive DeriveItem where
  | colExpr (name : Ident) (expr : RowExpr)
  | bucketCol (name : Ident) (source : Ident) (cuts : List Literal) (labels : List String)
  | coarsenCol (name : Ident) (source : Ident) (allow : List String) (other : String)
  deriving BEq, Repr, Inhabited

inductive WindowFn where
  | lag (col : Ident) (offset : Nat)
  | lead (col : Ident) (offset : Nat)
  | rowNumber
  | rank (col : Ident)
  | runningSum (col : Ident)
  | rollingMean (col : Ident) (windowSize : Nat)
  deriving DecidableEq, Repr, Inhabited

structure WindowItem where
  name  : Ident
  fn    : WindowFn
  over  : List Ident
  order : List (Ident × SortDir)
  deriving DecidableEq, Repr, Inhabited

structure RowLit where
  cells : List Literal
  deriving DecidableEq, Repr, Inhabited

abbrev Suffixes := Option (String × String)

inductive DedupeKeep where
  | first
  | last
  deriving DecidableEq, Repr, Inhabited

mutual
inductive CaseArm where
  | mk (ctor : Ident) (binders : List Ident) (body : Expr)
  deriving BEq, Repr

inductive Expr where
  | lit (v : Literal)
  | var (name : Ident)
  | constRef (name : Ident)
  | letE (name : Ident) (lty : LTy) (bound : Expr) (body : Expr)
  | ifE (cond : Expr) (thenBr : Expr) (elseBr : Expr)
  | caseE (scrut : Expr) (arms : List CaseArm)
  | lam (params : List (Ident × LTy)) (pc : TagSet) (ret : LTy) (body : Expr)
  | app (fnExpr : Expr) (args : List Expr)
  | call (fnName : Ident) (args : List Expr)
  | join (label : Ident) (params : List (Ident × LTy)) (rhs : Expr) (body : Expr)
  | jump (label : Ident) (args : List Expr)
  | tuple (elems : List Expr)
  | proj (tup : Expr) (idx : Nat)
  | ctor (typeName : Ident) (ctorName : Ident) (args : List Expr)
  | tableLit (schema : TableTy) (rows : List RowLit)
  | prim (op : PrimOp) (args : List Expr)
  | rel (plan : Plan)
  | host (op : HostOp) (args : List Expr)
  | stop (kind : BugKind) (detail : Option Expr)
  | fail (msg : Expr)
  deriving BEq, Repr

inductive Plan where
  | sourceExpr (e : Expr)
  | sourceDB (cap : Expr) (tableName : Ident) (schema : TableTy)
  | select (input : Plan) (cols : List Ident)
  | drop (input : Plan) (cols : List Ident)
  | rename (input : Plan) (pairs : List (Ident × Ident))
  | derive (input : Plan) (items : List DeriveItem)
  | filter (input : Plan) (pred : RowExpr)
  | distinct (input : Plan) (cols : List Ident)
  | dedupeBy (input : Plan) (keys : List Ident) (orderBy : List (Ident × SortDir)) (keep : DedupeKeep)
  | sort (input : Plan) (keys : List (Ident × SortDir))
  | limit (input : Plan) (n : Nat)
  | join (kind : JoinKind) (left : Plan) (right : Plan) (on : JoinOn) (suffixes : Suffixes)
  | union (left : Plan) (right : Plan)
  | groupBy (input : Plan) (keys : List Ident)
  | summarize (input : Plan) (aggs : List AggItem) (distinctKey : Option Ident)
  | summaryPost (input : Plan) (derives : List (Ident × RowExpr × AggKind)) (drops : List Ident)
  | suppressSmallGroups (input : Plan) (minK : Nat) (distinctBy : Option Ident) (mode : SuppressMode)
  | shuffle (input : Plan) (seed : Expr)
  | suppressSmallCells (input : Plan) (byCols : List Ident) (minK : Nat) (distinctBy : Option Ident)
  | window (input : Plan) (items : List WindowItem)
  | fillGaps (input : Plan) (col : Ident) (stepMicros : Int) (over : List Ident)
      (fill : List (Ident × Literal))
  | pivotWider (input : Plan) (namesFrom : Ident) (valuesFrom : Ident)
      (staticCols : List Ident) (fill : Literal)
  | unnest (input : Plan) (col : Ident) (separator : Option String)
  | pivotLonger (input : Plan) (cols : List Ident) (namesTo : Ident) (valuesTo : Ident)
      (valueTy : ScalarTy) (valueTags : TagSet)
  | crosstab (input : Plan) (rowsCol : Ident) (colsCol : Ident)
      (valuesCol : Ident) (fill : Literal)
  | redact (input : Plan) (col : Ident) (replacement : String)
  | pseudonymize (input : Plan) (col : Ident) (secret : Expr)
      (version : Option String) (clears : List Tag)
  deriving BEq, Repr
end

instance : Inhabited Expr := ⟨.lit .unit⟩
instance : Inhabited Plan := ⟨.sourceExpr (.lit .unit)⟩

/-! ## Policies (`dana.policy`), Top-Level Declarations, Metadata & `Program` -/

structure PolicyWriteRule where
  db    : Ident
  table : Ident
  tags  : TagSet
  deriving DecidableEq, Repr, Inhabited

/-- Parsed optional `dana.policy` repository upper bound. -/
structure Policy where
  minGroupSize           : Nat := 5
  forbidManualDeclassify : Bool := false
  forbidReplSensitive    : Bool := false
  forbidLocalHttp        : Bool := false
  forbidLocalSocket      : Bool := false
  forbidRawSql           : Bool := false
  forbidHttps            : Bool := false
  forbidWriteFiles       : Bool := false
  forbidSecret           : Bool := false
  requireAttestation     : Bool := false
  trustedPubkeys         : List String := []
  allowConsole           : TagSet := TagSet.empty
  allowExport            : List (String × TagSet) := []
  allowHttps             : List (String × TagSet) := []
  allowLocalHttp         : List (String × TagSet) := []
  allowS3List            : List (String × TagSet) := []
  allowS3Read            : List (String × TagSet) := []
  allowLocalSocket       : List (String × TagSet) := []
  allowWrite             : List PolicyWriteRule := []
  deriving DecidableEq, Repr, Inhabited

namespace Policy
def isLegacyCompatible (p : Policy) : Bool :=
  !p.forbidLocalHttp &&
  !p.forbidLocalSocket &&
  !p.forbidRawSql &&
  !p.forbidHttps &&
  !p.forbidWriteFiles &&
  !p.forbidSecret &&
  !p.requireAttestation &&
  p.trustedPubkeys.isEmpty &&
  p.allowLocalHttp.isEmpty &&
  p.allowS3List.isEmpty &&
  p.allowS3Read.isEmpty &&
  p.allowLocalSocket.isEmpty
end Policy

structure CtorDecl where
  name   : Ident
  fields : List LTy
  deriving DecidableEq, Repr, Inhabited

structure DataDecl where
  name  : Ident
  ctors : List CtorDecl
  deriving DecidableEq, Repr, Inhabited

def lookupDataTagBound (bounds : List (Ident × TagSet)) (dName : Ident) : TagSet :=
  match bounds.find? (fun p => p.1 == dName) with
  | some (_, ts) => ts
  | none => TagSet.empty

def DataDecl.directTagBound (d : DataDecl) : TagSet :=
  TagSet.unionList (d.ctors.map (fun c => TagSet.unionList (c.fields.map LTy.allTags)))

def dataTagBoundsInit (datas : List DataDecl) : List (Ident × TagSet) :=
  datas.map (fun d => (d.name, d.directTagBound))

def dataTagBoundsStep (datas : List DataDecl) (cur : List (Ident × TagSet)) :
    List (Ident × TagSet) :=
  datas.map (fun d =>
    let childTags := TagSet.unionList (d.ctors.flatMap (fun c =>
      c.fields.flatMap (fun f => (tyDataNames f.ty).map (lookupDataTagBound cur))))
    (d.name, (lookupDataTagBound cur d.name).union childTags))

def dataTagBoundsIter (datas : List DataDecl) : Nat → List (Ident × TagSet) →
    List (Ident × TagSet)
  | 0, acc => acc
  | n + 1, acc => dataTagBoundsIter datas n (dataTagBoundsStep datas acc)

def datasTagBound (datas : List DataDecl) (dName : Ident) : TagSet :=
  lookupDataTagBound (dataTagBoundsIter datas datas.length (dataTagBoundsInit datas)) dName

def isDataFieldTagClosed (datas : List DataDecl) (dName : Ident) (f : LTy) : Bool :=
  let bound := datasTagBound datas dName
  f.allTags.subset bound &&
  (tyDataNames f.ty).all (fun n => (datasTagBound datas n).subset bound)

def isDatasTagClosed (datas : List DataDecl) : Bool :=
  datas.all (fun d => d.ctors.all (fun c => c.fields.all (isDataFieldTagClosed datas d.name)))

def ScalarTy.fullTags (datas : List DataDecl) : ScalarTy → TagSet
  | .data n => datasTagBound datas n
  | .option inner => inner.fullTags datas
  | _ => TagSet.empty

def ColSpec.fullTags (datas : List DataDecl) (c : ColSpec) : TagSet :=
  c.tags.union (c.ty.fullTags datas)

def TableTy.fullTags (datas : List DataDecl) (tt : TableTy) : TagSet :=
  (tt.rowTags.union tt.orderTags).union (TagSet.unionList (tt.cols.map (ColSpec.fullTags datas)))

mutual
def Ty.fullTags (datas : List DataDecl) : Ty → TagSet
  | .unit | .bool | .int | .decimal | .float | .text | .bytes => TagSet.empty
  | .date | .timestamp | .duration => TagSet.empty
  | .option inner => inner.fullTags datas
  | .result okTy errTy => (okTy.fullTags datas).union (errTy.fullTags datas)
  | .tuple elems => LTy.fullTagsList datas elems
  | .list elem => elem.fullTags datas
  | .map k v => (k.fullTags datas).union (v.fullTags datas)
  | .data n => datasTagBound datas n
  | .table tt => tt.fullTags datas
  | .dynamicTable ts | .chart ts | .report ts | .profile ts => ts
  | .linearModel | .statTest => TagSet.empty
  | .fn params pc ret => (LTy.fullTagsList datas params).union (pc.union (ret.fullTags datas))
  | .args | .clock | .readFiles | .readDB _ | .rawReadDB _ => TagSet.empty
  | .secret _ => TagSet.singleton "secret"
  | .console allows => allows
  | .writeFiles _ allows => allows
  | .writeTable _ _ _ _ allows => allows
  | .httpsAllow _ allows => allows
  | .localHttpAllow _ allows => allows
  | .s3Allow _ allows => allows
  | .localSocketAllow _ allows => allows
  | .declassify allows => allows

def LTy.fullTags (datas : List DataDecl) : LTy → TagSet
  | .mk ty ts => (ty.fullTags datas).union ts

def LTy.fullTagsList (datas : List DataDecl) : List LTy → TagSet
  | [] => TagSet.empty
  | l :: ls => (l.fullTags datas).union (LTy.fullTagsList datas ls)
end

@[simp] theorem ScalarTy.fullTags_empty_or_subset : True := trivial

structure SchemaDecl where
  name   : Ident
  schema : TableTy
  keys   : List (List Ident) := []
  deriving DecidableEq, Repr, Inhabited

structure ConstDecl where
  name  : Ident
  lty   : LTy
  value : Literal
  deriving DecidableEq, Repr, Inhabited

inductive FunKind where
  | function
  | test
  | exampleDecl
  | promise
  deriving DecidableEq, Repr, Inhabited

namespace FunKind
def isSpec : FunKind → Bool
  | .function => false
  | .test | .exampleDecl | .promise => true
end FunKind

structure FunDecl where
  name   : Ident
  kind   : FunKind := .function
  isPure : Bool := false
  params : List (Ident × LTy)
  pc     : TagSet := TagSet.empty
  ret    : LTy
  body   : Expr
  deriving BEq, Repr, Inhabited

structure SourceSpan where
  file      : String
  startLine : Nat
  startCol  : Nat
  endLine   : Nat
  endCol    : Nat
  deriving DecidableEq, Repr, Inhabited

structure MetaEntry where
  nodeId   : Ident
  origName : Option String := none
  span     : Option SourceSpan := none
  deriving DecidableEq, Repr, Inhabited

/-- Lossless compiler diagnostic metadata. Never read by typing or evaluation. -/
structure CompilerMetadata where
  entries : List MetaEntry := []
  deriving DecidableEq, Repr, Inhabited

structure CoreVersion where
  major : Nat := 1
  minor : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure Program where
  version  : CoreVersion := { major := 1, minor := 0 }
  tags     : List Tag := []
  policy   : Option Policy := none
  datas    : List DataDecl := []
  schemas  : List SchemaDecl := []
  consts   : List ConstDecl := []
  funs     : List FunDecl := []
  entry    : Option Ident := none
  metadata : CompilerMetadata := {}
  deriving BEq, Repr, Inhabited

namespace Program

def findData? (prog : Program) (name : Ident) : Option DataDecl :=
  prog.datas.find? (fun d => d.name == name)

def findSchema? (prog : Program) (name : Ident) : Option SchemaDecl :=
  prog.schemas.find? (fun s => s.name == name)

def findConst? (prog : Program) (name : Ident) : Option ConstDecl :=
  prog.consts.find? (fun c => c.name == name)

def findFun? (prog : Program) (name : Ident) : Option FunDecl :=
  prog.funs.find? (fun f => f.name == name)

def minGroupFloor (prog : Program) : Nat :=
  match prog.policy with
  | none => 5
  | some p => Nat.max 5 p.minGroupSize

def dataTagBound (prog : Program) (dName : Ident) : TagSet :=
  datasTagBound prog.datas dName

def isDataTagClosed (prog : Program) : Bool :=
  isDatasTagClosed prog.datas

def tyFullTags (prog : Program) (ty : Ty) : TagSet :=
  ty.fullTags prog.datas

def ltyFullTags (prog : Program) (lty : LTy) : TagSet :=
  lty.fullTags prog.datas

def colFullTags (prog : Program) (c : ColSpec) : TagSet :=
  c.fullTags prog.datas

end Program

end DanaCore
