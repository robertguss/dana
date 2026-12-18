import DanaCore.KeyTransport

namespace DanaCore

theorem row_width {t r} (h : rowConforms t r) : r.length = t.names.length := by
  simpa [TableTy.names] using h.1

theorem lookup_missing {ns : List String} {n} (absent : n ∉ ns) (row : List Value) :
    (ns.zip row).lookup n = none := by
  induction ns generalizing row with
  | nil => simp
  | cons a ns ih =>
    simp at absent
    cases row <;> simp [List.lookup,beq_eq_false_iff_ne.mpr absent.1,ih absent.2]

theorem lookup_prefix {ns : List String} {row : List Value} (size : row.length = ns.length)
    {n} (mem : n ∈ ns) (more extra) :
    ((ns ++ more).zip (row ++ extra)).lookup n = (ns.zip row).lookup n := by
  obtain ⟨v,h⟩ := lookup_present size mem
  rw [List.zip_append size.symm,List.lookup_append,h]
  rfl

theorem prefix_reflect {ns more k l : List String} {x y u v : List Value}
    (sx : x.length = ns.length) (sy : y.length = ns.length)
    (size : (x ++ u).length = (y ++ v).length) (sub : k ⊆ l)
    (eq : project (ns ++ more) l (x ++ u) = project (ns ++ more) l (y ++ v)) :
    project ns k x = project ns k y := by
  apply project_congr
  intro n hn
  by_cases mem : n ∈ ns
  · simpa only [lookup_prefix sx mem,lookup_prefix sy mem] using
      (project_agree _ _ _ _ size).mp eq n (sub hn)
  · rw [lookup_missing mem,lookup_missing mem]

def extraNames (b : TableTy) (ns : List String) := b.names.filter (!ns.contains ·)

theorem join_names {kind a b ns d} (ordinary : kind ≠ Kind.semi ∧ kind ≠ .anti) :
    (joinFields kind a b ns d).map Field.name = a.names ++ extraNames b ns := by
  simp only [joinFields,beq_eq_false_iff_ne.mpr ordinary.1,beq_eq_false_iff_ne.mpr ordinary.2,
    Bool.false_or,ite_false,Bool.false_eq_true,List.map_append,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply,leftJoinField]
    split <;> try rfl
    split <;> rfl
  · simp [extraNames,TableTy.names,List.filter_map,Function.comp_def,rightJoinField]

theorem joined_prefix (kind b ns x y) : ∃ tail, joined kind b ns x y = x ++ tail := by
  cases y <;> simp only [joined]
  · split
    · exact ⟨_,rfl⟩
    · exact ⟨[],by simp⟩
  · exact ⟨_,rfl⟩

theorem raise_lookup (ns : List String) (row : List Value) (n) (outer : Bool) :
    (ns.zip (if outer then row.map (fun v => {v with ty := ⟨v.ty.base,true⟩}) else row)).lookup n
      = ((ns.zip row).lookup n).map (fun v => if outer then {v with ty := ⟨v.ty.base,true⟩} else v) := by
  cases outer
  · simp
  induction ns generalizing row with
  | nil => simp
  | cons a ns ih =>
    cases row with
    | nil => simp
    | cons v vs =>
      by_cases eq : n = a
      · simp [eq]
      · simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using ih vs

theorem typed_lookup_injective {b y z n} (hy : rowConforms b y) (hz : rowConforms b z)
    (mem : n ∈ b.names) (unique : b.names.Nodup) (outer : Bool)
    (same : ((b.names.zip y).lookup n).map (fun v => if outer then {v with ty := ⟨v.ty.base,true⟩} else v) =
      ((b.names.zip z).lookup n).map (fun v => if outer then {v with ty := ⟨v.ty.base,true⟩} else v)) :
    (b.names.zip y).lookup n = (b.names.zip z).lookup n := by
  obtain ⟨f,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨⟨ty,u⟩,hu,e,_⟩ := lookup_value hy (unique_lookup b unique f h)
  obtain ⟨⟨ty',v⟩,hv,e',_⟩ := lookup_value hz (unique_lookup b unique f h)
  rw [hu,hv] at same ⊢
  change ty = f.ty at e
  change ty' = f.ty at e'
  subst ty ty'
  cases outer <;> simp_all

end DanaCore

namespace DanaCore

theorem label_names {t : TableTy} {ns d} (ok : t.labels ns = .ok d) : ns ⊆ t.names := by
  unfold TableTy.labels at ok
  obtain ⟨_,req,fold⟩ := ok_bind ok
  clear ok req
  generalize bottom = l at fold
  induction ns generalizing l with
  | nil => simp
  | cons n ns ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨_,head,tail⟩ := ok_bind fold
    obtain ⟨f,h,_⟩ := ok_bind head
    have name := lookup_name h
    unfold TableTy.lookup at h
    split at h <;> try contradiction
    rename_i found
    cases h
    intro m mem
    rcases List.mem_cons.mp mem with rfl|hm
    · exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some found,name⟩
    · exact ih _ tail hm

theorem matched_lookup {a b : TableTy} {ns x y n}
    (left : rowConforms a x) (right : rowConforms b y) (la : ns ⊆ a.names) (lb : ns ⊆ b.names)
    (hit : matchesOn a.names b.names ns x y) (mem : n ∈ ns) :
    ((a.names.zip x).lookup n).map Value.payload = ((b.names.zip y).lookup n).map Value.payload := by
  simp [matchesOn] at hit
  have ha := lookup_project (row_width left) la mem
  have hb := lookup_project (row_width right) lb mem
  rw [← ha,← hb]
  have hzip : (ns.zip (project a.names ns x)).map (fun p => (p.1, p.2.payload)) =
      (ns.zip (project b.names ns y)).map (fun p => (p.1, p.2.payload)) := by
    have hmap : ∀ (l : List String) (vs : List Value),
        (l.zip vs).map (fun p => (p.1, p.2.payload)) = l.zip (vs.map Value.payload) := by
      intro l vs
      induction l generalizing vs with
      | nil => rfl
      | cons m ms ih => cases vs with | nil => rfl | cons v ws => simp [ih]
    rw [hmap,hmap,hit.2]
  have hlk : ∀ (ps : List (String × Value)) (m : String),
      (ps.lookup m).map Value.payload = (ps.map fun p => (p.1, p.2.payload)).lookup m := by
    intro ps m
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons,List.lookup]
      cases (m == p.1) <;> simp [ih]
  rw [hlk,hlk,hzip]

theorem right_lookup {a b : TableTy} {ns x y n} (kind : Kind)
    (left : rowConforms a x) (right : rowConforms b y)
    (unique : (a.names ++ extraNames b ns).Nodup) (mem : n ∈ extraNames b ns) :
    ((a.names ++ extraNames b ns).zip (joined kind b ns x (some y))).lookup n =
      ((b.names.zip y).lookup n).map (fun v => if kind.outer then {v with ty := ⟨v.ty.base,true⟩} else v) := by
  have absent : n ∉ a.names := fun h => (List.nodup_append.mp unique).2.2 _ h _ mem rfl
  have names : (b.fields.filter (fun f => !ns.contains f.name)).map Field.name = extraNames b ns := by
    simp [extraNames,TableTy.names,List.filter_map,Function.comp_def]
  rw [joined,names,List.zip_append (row_width left).symm,List.lookup_append,lookup_missing absent]
  simp only [Option.none_or,raise_lookup]
  rw [lookup_project (keep := extraNames b ns) (row_width right) (fun _ h => (List.mem_filter.mp h).1) mem]

theorem right_reflect {a b : TableTy} {ns x x' y y' k l kind}
    (la : ns ⊆ a.names) (lb : ns ⊆ b.names) (unique : (a.names ++ extraNames b ns).Nodup)
    (ub : b.names.Nodup) (hx : rowConforms a x) (hx' : rowConforms a x')
    (hy : rowConforms b y) (hy' : rowConforms b y')
    (hit : matchesOn a.names b.names ns x y) (hit' : matchesOn a.names b.names ns x' y')
    (size : (joined kind b ns x (some y)).length = (joined kind b ns x' (some y')).length)
    (sub : k ⊆ l)
    (eq : project (a.names ++ extraNames b ns) l (joined kind b ns x (some y)) =
      project (a.names ++ extraNames b ns) l (joined kind b ns x' (some y'))) :
    project b.names k y = project b.names k y' := by
  apply project_congr
  intro n hn
  have same := (project_agree _ _ _ _ size).mp eq n (sub hn)
  by_cases mem : n ∈ ns
  · have hpay : ((b.names.zip y).lookup n).map Value.payload = ((b.names.zip y').lookup n).map Value.payload := by
      rw [← matched_lookup hx hy la lb hit mem,← matched_lookup hx' hy' la lb hit' mem]
      rw [joined,joined,lookup_prefix (row_width hx) (la mem),lookup_prefix (row_width hx') (la mem)] at same
      exact congrArg (Option.map Value.payload) same
    exact lookup_eq_of_payload ((row_types hy).trans (row_types hy').symm) n hpay
  by_cases present : n ∈ b.names
  · have rest : n ∈ extraNames b ns := by simp [extraNames,present,mem]
    rw [right_lookup kind hx hy unique rest,right_lookup kind hx' hy' unique rest] at same
    exact typed_lookup_injective hy hy' present ub kind.outer same
  · rw [lookup_missing present,lookup_missing present]

theorem same_key_row {xs key} (unique : keyUnique key xs) {x y}
    (hx : x ∈ xs) (hy : y ∈ xs) (eq : key x = key y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have same := congrArg Fin.val (indexed_unique unique ⟨i,hi⟩ ⟨j,hj⟩ eq)
  change i = j at same
  subst j
  rfl

end DanaCore

namespace DanaCore

theorem ordinary_rows {kind : Kind} (ordinary : kind ≠ .semi ∧ kind ≠ .anti) (a b ns ys x) :
    joinRow kind a b ns ys x =
      if kind.outer && (ys.filter (matchesOn a.names b.names ns x)).isEmpty then
        [joined kind b ns x none]
      else (ys.filter (matchesOn a.names b.names ns x)).map (fun y => joined kind b ns x (some y)) := by
  cases kind <;> simp [joinRow,joinPartners] at ordinary ⊢ <;> split <;> simp

theorem join_key {kind a b ns xs ys k}
    (ordinary : kind ≠ .semi ∧ kind ≠ .anti)
    (la : ns ⊆ a.names) (lb : ns ⊆ b.names) (unique : (a.names ++ extraNames b ns).Nodup)
    (left : typedBag a xs) (right : typedBag b ys)
    (width : ∀ x ∈ xs, ∀ r ∈ joinRow kind a b ns ys x, r.length = (a.names ++ extraNames b ns).length)
    (across : (∃ l, l ⊆ k ∧ keyUnique (project a.names l) xs) ∨
      (kind.outer = false ∧ keyUnique (project a.names ns) xs ∧ keyUnique (project b.names k) ys))
    (withinRow : (∀ x ∈ xs, (joinRow kind a b ns ys x).length ≤ 1) ∨
      (∃ l, l ⊆ k ∧ keyUnique (project b.names l) ys)) :
    keyUnique (project (a.names ++ extraNames b ns) k) (xs.flatMap (joinRow kind a b ns ys)) := by
  rw [keyUnique,List.pairwise_map,List.pairwise_flatMap]
  constructor
  · intro x hx
    rcases withinRow with small|⟨l,sub,key⟩
    · exact List.pairwise_map.mp (singleton_key (small x hx) (project (a.names ++ extraNames b ns) k))
    have size := width x hx
    rw [ordinary_rows ordinary] at size ⊢
    split at size
    · rename_i h; rw [ite_eq_left h]; simp
    rename_i h
    rw [ite_eq_right h,List.pairwise_map]
    have filtered := (List.pairwise_map.mp key).sublist
      (List.filter_sublist (p := matchesOn a.names b.names ns x))
    apply filtered.imp_of_mem
    intro y z hy hz ne eq
    have len := (size _ (List.mem_map_of_mem hy)).trans (size _ (List.mem_map_of_mem hz)).symm
    obtain ⟨my,hit⟩ := List.mem_filter.mp hy
    obtain ⟨mz,hit'⟩ := List.mem_filter.mp hz
    exact ne (right_reflect la lb unique right.1 (left.2 x hx) (left.2 x hx)
      (right.2 y my) (right.2 z mz) hit hit' len sub eq)
  rcases across with ⟨l,sub,key⟩|⟨inner,key,rkey⟩
  · apply (List.pairwise_map.mp key).imp_of_mem
    intro x z hx hz ne u hu v hv eq
    have len := (width x hx u hu).trans (width z hz v hv).symm
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨_,eu⟩ := joined_prefix kind b ns x y
    obtain ⟨_,ev⟩ := joined_prefix kind b ns z w
    rw [eu,ev] at len eq
    exact ne (prefix_reflect (row_width (left.2 x hx)) (row_width (left.2 z hz)) len sub eq)
  · apply (List.pairwise_map.mp key).imp_of_mem
    intro x z hx hz ne u hu v hv eq
    have len := (width x hx u hu).trans (width z hz v hv).symm
    simp only [ordinary_rows ordinary,inner,Bool.false_and,Bool.false_eq_true,ite_false] at hu hv
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨my,hit⟩ := List.mem_filter.mp my
    obtain ⟨mw,hit'⟩ := List.mem_filter.mp mw
    have same := right_reflect la lb unique right.1 (left.2 x hx) (left.2 z hz)
      (right.2 y my) (right.2 w mw) hit hit' len (List.Subset.refl k) eq
    have identical := same_key_row rkey my mw same
    subst w
    simp [matchesOn] at hit hit'
    exact ne (project_eq_of_payload ((row_types (left.2 x hx)).trans (row_types (left.2 z hz)).symm)
      (hit.2.trans hit'.2.symm))

end DanaCore

namespace DanaCore

theorem join_grain (kind a b ns out xs ys) (checked : joinType kind a b ns = .ok out)
    (unique : out.names.Nodup) (left : typedBag a xs) (right : typedBag b ys)
    (ga : grainHolds a.names a.grain xs) (gb : grainHolds b.names b.grain ys) :
    grainHolds out.names out.grain (xs.flatMap (joinRow kind a b ns ys)) := by
  have tx := fun x hx => row_types (left.2 x hx)
  have ty := fun y hy => row_types (right.2 y hy)
  have sx := fun x hx => row_width (left.2 x hx)
  have typed := join_schema _ _ _ _ _ _ _ checked right.1 left.2 right.2
  unfold joinType at checked
  obtain ⟨_,_,checked⟩ := ok_bind checked
  obtain ⟨_,ha,checked⟩ := ok_bind checked
  obtain ⟨_,hb,checked⟩ := ok_bind checked
  obtain ⟨_,_,checked⟩ := ok_bind checked
  obtain ⟨g,hg,checked⟩ := ok_bind checked
  cases checked
  refine ⟨join_singleton kind a b ns xs ys g tx ty ga gb hg,?_⟩
  unfold joinGrain at hg
  split at hg
  · rename_i h
    cases hg
    simp at h
    have sub := selected_sublist (existence_sublist a b ns ys xs kind h)
    rcases h with rfl|rfl <;> simpa [TableTy.names,canonicalizeFields_names,joinFields] using (selected_grain sub ga).2
  rename_i ordinary
  simp at ordinary
  obtain ⟨_,_,hg⟩ := ok_bind hg
  obtain ⟨_,_,hg⟩ := ok_bind hg
  cases hg
  simp only [TableTy.names,canonicalizeFields_names,join_names ordinary] at unique ⊢
  have width : ∀ x ∈ xs, ∀ r ∈ joinRow kind a b ns ys x, r.length = (a.names ++ extraNames b ns).length := by
    intro x hx r hr
    simpa only [TableTy.names,canonicalizeFields_names,join_names ordinary] using
      row_width (typed r (List.mem_flatMap.mpr ⟨x,hx,hr⟩))
  intro k hk
  have build := join_key (k := k) ordinary (label_names ha) (label_names hb) unique left right width
  rcases List.mem_append.mp hk with h|h
  · rcases List.mem_append.mp h with h|h
    · split at h <;> try contradiction
      rename_i covered
      exact build (.inl ⟨k,List.Subset.refl _,ga.2 k h⟩)
        (.inl fun x _ => left_copy_bound _ _ _ _ _ _ ty gb (.inr (.inr covered)))
    · split at h <;> try contradiction
      rename_i safe
      simp at safe
      exact build (.inr ⟨safe.2,covers_unique sx ga safe.1,gb.2 k h⟩)
        (.inr ⟨k,List.Subset.refl _,gb.2 k h⟩)
  · obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact build (.inl ⟨l,by simp,ga.2 l hl⟩) (.inr ⟨r,by simp,gb.2 r hr⟩)

end DanaCore
