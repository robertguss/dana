import DanaCore.JoinKeys

namespace DanaCore

theorem recovered_key {xs ys : Rows} {old new back : List Value → List Value}
    (unique : keyUnique old xs) (recover : ys.map back = xs)
    (reflects : ∀ x ∈ ys, ∀ y ∈ ys, new x = new y → old (back x) = old (back y)) :
    keyUnique new ys := by
  subst xs
  rw [keyUnique,List.pairwise_map,List.pairwise_map] at unique
  exact List.pairwise_map.mpr (unique.imp_of_mem fun hx hy ne eq => ne (reflects _ hx _ hy eq))

theorem window_grain (t ns os ws rows ys more) (typed : typedBag t rows)
    (valid : grainHolds t.names t.grain rows)
    (size : ∀ y ∈ ys, y.length = (t.names ++ more).length)
    (run : windowRows t ns os ws rows = .ok ys) :
    grainHolds (t.names ++ more) t.grain ys := by
  unfold windowRows at run
  obtain ⟨args,_,run⟩ := ok_bind run
  have back : ys.map (project (t.names ++ more) t.names) = rows := by
    rw [mapped_projection run Prod.fst _ ?_]
    · simp
    intro x hx y h
    obtain ⟨_,_,h⟩ := ok_bind h
    cases h
    have mem : x.1 ∈ rows := by
      have pair := List.mem_map_of_mem (f := Prod.fst) hx
      simpa using pair
    exact project_prefix _ _ _ _ (row_width (typed.2 _ mem)) typed.1
  have extendsRow : ∀ y ∈ ys, ∃ x ∈ rows, ∃ tail, y = x ++ tail := by
    intro y hy
    obtain ⟨x,hx,h⟩ := mapped_ok run y hy
    obtain ⟨_,_,h⟩ := ok_bind h
    cases h
    exact ⟨x.1,by simpa using List.mem_map_of_mem (f := Prod.fst) hx,_,rfl⟩
  refine ⟨fun h => by simpa using (back.symm ▸ valid.1 h : (ys.map (project (t.names ++ more) t.names)).length ≤ 1),?_⟩
  intro k hk
  apply recovered_key (valid.2 k hk) back
  intro x hx y hy eq
  obtain ⟨u,hu,_,rfl⟩ := extendsRow x hx
  obtain ⟨v,hv,_,rfl⟩ := extendsRow y hy
  have su := row_width (typed.2 _ hu)
  have sv := row_width (typed.2 _ hv)
  rw [project_prefix _ _ _ _ su typed.1,project_prefix _ _ _ _ sv typed.1]
  exact prefix_reflect su sv ((size _ hx).trans (size _ hy).symm) (List.Subset.refl k) eq

theorem lookup_renamed {ns : List String} {row : List Value} (f : String → String)
    (size : row.length = ns.length) (unique : (ns.map f).Nodup) {n} (mem : n ∈ ns) :
    ((ns.map f).zip row).lookup (f n) = (ns.zip row).lookup n := by
  induction ns generalizing row with
  | nil => contradiction
  | cons a ns ih =>
    cases row with
    | nil => simp at size
    | cons v vs =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      by_cases eq : n = a
      · simp [eq]
      have rest : n ∈ ns := by simpa [eq] using mem
      have ne : f n ≠ f a := fun h => fresh (List.mem_map.mpr ⟨n,rest,h⟩)
      simpa [List.lookup,beq_eq_false_iff_ne.mpr eq,beq_eq_false_iff_ne.mpr ne] using
        ih (by simpa using size : vs.length = ns.length) tail rest

theorem renamed_grain (t rows f) (typed : typedBag t rows)
    (valid : grainHolds t.names t.grain rows) (unique : (t.names.map f).Nodup) :
    grainHolds (t.names.map f) {t.grain with keys := t.grain.keys.map (·.map f)} rows := by
  refine ⟨valid.1,?_⟩
  intro k hk
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
  apply recovered_key (valid.2 l hl) (List.map_id rows)
  intro x hx y hy eq
  have sx := row_width (typed.2 x hx)
  have sy := row_width (typed.2 y hy)
  apply project_congr
  intro n hn
  by_cases mem : n ∈ t.names
  · exact (lookup_renamed f sx unique mem).symm.trans
      (((project_agree _ _ _ _ (sx.trans sy.symm)).mp eq _ (List.mem_map_of_mem hn)).trans
        (lookup_renamed f sy unique mem))
  · exact (lookup_missing mem x).trans (lookup_missing mem y).symm

end DanaCore

namespace DanaCore

theorem prefix_projection {ns k : List String} {row : List Value} (size : row.length = ns.length)
    (sub : k ⊆ ns) (more extra) :
    project (ns ++ more) k (row ++ extra) = project ns k row :=
  project_congr k fun _ h => lookup_prefix size (sub h) more extra

def stackedName (c : String) : Value := ⟨⟨.text,false⟩,.text c⟩

theorem stack_projection {t} {cols : List String} {n v r k} (typed : rowConforms t r) (unique : t.names.Nodup)
    (fresh : n ∉ t.names.filter (!cols.contains ·))
    (intact : k ⊆ t.names.filter (!cols.contains ·)) (c : String) :
    let keep := t.names.filter (!cols.contains ·)
    project (keep ++ [n,v]) (k ++ [n])
      (project t.names keep r ++ [stackedName c] ++ project t.names [c] r) =
      project t.names k r ++ [stackedName c] := by
  let keep := t.names.filter (!cols.contains ·)
  have sub : keep ⊆ t.names := fun _ h => (List.mem_filter.mp h).1
  have size : (project t.names keep r).length = keep.length := by
    simpa [keep,TableTy.names,List.filter_map,Function.comp_def] using
      (filtered_projection t r (!cols.contains ·) unique typed).1
  dsimp only
  rw [List.append_assoc]
  have head := prefix_projection size intact [n,v] ([stackedName c] ++ project t.names [c] r)
  rw [intact_projection (row_width typed) sub intact] at head
  unfold project at head size ⊢
  rw [List.filterMap_append,head,List.zip_append size.symm]
  simp only [List.filterMap_cons,List.lookup_append]
  simp [lookup_missing (ns := keep) fresh]

theorem longer_grain (t) (cols : List String) (n v rows) (typed : typedBag t rows)
    (valid : grainHolds t.names t.grain rows) (different : cols.Nodup)
    (unique : (t.names.filter (!cols.contains ·) ++ [n,v]).Nodup) :
    let keep := t.names.filter (!cols.contains ·)
    grainHolds (keep ++ [n,v])
      ⟨(t.grain.keys.filter (subsetNames · keep)).map (· ++ [n]),t.grain.singleton && cols.length == 1⟩
      (longer t cols rows) := by
  have fresh : n ∉ t.names.filter (!cols.contains ·) :=
    fun h => (List.nodup_append.mp unique).2.2 _ h _ List.mem_cons_self rfl
  constructor
  · intro h
    simp at h
    have small := valid.1 h.1
    match rows with
    | [] => simp [longer]
    | [_] => simp [longer,h.2]
    | _::_::_ => simp at small
  intro k hk
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
  obtain ⟨mem,intact⟩ := List.mem_filter.mp hl
  have sub : l ⊆ t.names.filter (!cols.contains ·) := by intro x hx; exact List.contains_iff_mem.mp (List.all_eq_true.mp intact x hx)
  rw [keyUnique,List.pairwise_map,longer,List.pairwise_flatMap]
  constructor
  · intro x hx
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ different
    intro c d ne eq
    erw [stack_projection (typed.2 _ hx) typed.1 fresh sub c,
      stack_projection (typed.2 _ hx) typed.1 fresh sub d] at eq
    exact ne (by simpa [stackedName] using eq)
  apply (List.pairwise_map.mp (valid.2 l mem)).imp_of_mem
  intro x y hx hy ne a ha b hb eq
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
  erw [stack_projection (typed.2 _ hx) typed.1 fresh sub c,
    stack_projection (typed.2 _ hy) typed.1 fresh sub d] at eq
  apply ne
  simpa using congrArg List.dropLast eq

end DanaCore
