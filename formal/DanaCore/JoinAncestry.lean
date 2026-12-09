import DanaCore.ExpansionAncestry

namespace DanaCore

theorem right_key_payloads {a b : AnnotatedBag} {kind ns key x y}
    (ta : typedBag a.ty a.rows) (tb : typedBag b.ty b.rows)
    (unique : (a.ty.names ++ extraNames b.ty ns).Nodup)
    (la : ns ⊆ a.ty.names) (lb : ns ⊆ b.ty.names) (keep : key ⊆ b.ty.names)
    (hx : (x,some y) ∈ matchRows kind a.ty b.ty ns a.rows b.rows) :
    let names := a.ty.names ++ extraNames b.ty ns
    (project names key (joined kind b.ty ns x.1 (some y.1))).map Value.payload =
      (project b.ty.names key y.1).map Value.payload := by
  obtain ⟨hy,xy⟩ := (match_members hx).2 y rfl
  have tx := ta.2 _ (indexed_mem (match_members hx).1)
  have ty := tb.2 _ (indexed_mem hy)
  apply project_payloads_congr
  intro m hm
  by_cases mem : m ∈ ns
  · obtain ⟨_,ex⟩ := joined_prefix kind b.ty ns x.1 (some y.1)
    rw [ex,lookup_prefix (row_width tx) (la mem),matched_lookup tx ty la lb xy mem]
  have extra : m ∈ extraNames b.ty ns := List.mem_filter.mpr ⟨keep hm,by simp [mem]⟩
  rw [right_lookup kind tx ty unique extra,Option.map_map]
  cases (b.ty.names.zip y.1).lookup m with
  | none => rfl
  | some v => cases kind.outer <;> rfl

theorem join_anchor (kind a b ns) : preservesAnchor (.join kind a b ns) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key origKey j m k parents typed check run mem _ next path
  simp only [inferRaw] at check
  obtain ⟨_,ha,check⟩ := ok_bind check
  obtain ⟨_,hb,check⟩ := ok_bind check
  obtain ⟨_,pa,rfl,ta,xa,va⟩ := parents a _ ha
  obtain ⟨_,pb,rfl,tb,xb,vb⟩ := parents b _ hb
  simp only [evalPlan,pa,pb,xa,xb,← ta,← tb] at run
  cases run
  rw [← ta,← tb] at check
  unfold joinType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,la,check⟩ := ok_bind check
  obtain ⟨_,lb,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [recoveryParent,pa,Option.map_some,Option.getD_some,← ta] at next
  split at next <;> try contradiction
  have erase := match_erase kind (prior a).ty (prior b).ty ns (prior a).rows (prior b).rows
  by_cases left : (prior a).ty.names.contains n
  · rw [ite_eq_left left] at next
    cases next
    obtain ⟨_,_,tx,keep,_,anchor⟩ := parent_anchor parents ha path
    apply projected_anchor anchor _ erase (fun z => some z.1)
    · simp only [planDeps,joinDeps,ite_eq_left left]; rfl
    · rintro ⟨x,y⟩ h _ e; cases e; exact (match_members h).1
    rintro ⟨x,y⟩ hx _ ex
    cases ex
    obtain ⟨_,eq⟩ := joined_prefix kind (prior b).ty ns x.1 (y.map Prod.fst)
    have names (l) : ∃ more, (canonicalizeFields (joinFields kind (prior a).ty (prior b).ty ns l)).map Field.name =
        (prior a).ty.names ++ more := by
      rw [canonicalizeFields_names]
      by_cases ordinary : kind ≠ .semi ∧ kind ≠ .anti
      · exact ⟨_,join_names ordinary⟩
      by_cases h : kind = .semi
      · subst kind; exact ⟨[],by simp [joinFields,TableTy.names]⟩
      have e : kind = .anti := by grind
      subst kind; exact ⟨[],by simp [joinFields,TableTy.names]⟩
    apply project_eq_congr
    intro s hs
    simp only [TableTy.names]
    generalize label : Label.join _ _ = l
    obtain ⟨_,e⟩ := names l
    rw [e,eq,lookup_prefix (row_width (tx.2 _ (indexed_mem (match_members hx).1))) (keep hs)]
    rfl
  rw [ite_eq_right left] at next
  cases next
  obtain ⟨_,_,_,keep,_,anchor⟩ := parent_anchor parents hb path
  have ordinary : kind ≠ .semi ∧ kind ≠ .anti := by
    constructor <;> rintro rfl <;> exact left (List.contains_iff_mem.mpr (by simpa [TableTy.names,canonicalizeFields_names,joinFields] using mem))
  have unique := typed.1
  simp only [TableTy.names,canonicalizeFields_names,join_names ordinary] at unique
  apply projected_anchor anchor _ erase Prod.snd
  · simp only [planDeps,joinDeps,ite_eq_right left]; rfl
  · rintro ⟨x,y⟩ h w e; exact ((match_members h).2 w e).1
  rintro ⟨x,y⟩ hx u ex
  change y = some u at ex
  subst y
  simp only [TableTy.names,canonicalizeFields_names,join_names ordinary]
  exact right_key_payloads va.keys.1 vb.keys.1 unique (label_names la) (label_names lb) keep hx

theorem union_field_names {shift : Nat} {fs gs out : List Field}
    (len : fs.length = gs.length)
    (h : (fs.zip gs).mapM (unionField shift) = .ok out) :
    out.map Field.name = fs.map Field.name := by
  induction fs generalizing gs out with
  | nil => cases gs <;> simp at len; cases h; rfl
  | cons f fs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      rw [List.zip_cons_cons,List.mapM_cons] at h
      obtain ⟨v,hv,h⟩ := ok_bind h
      obtain ⟨vs,tail,h⟩ := ok_bind h
      cases h
      unfold unionField at hv
      obtain ⟨_,_,hv⟩ := ok_bind hv
      cases hv
      simp only [List.map_cons,List.cons.injEq]
      exact ⟨trivial,ih (by simpa using len) tail⟩

theorem union_anchor {p i ctx t inputs bags perms macs ys prior a b d fuel n key origKey}
    (parents : lineageParents p inputs i bags prior)
    (check : inferRaw p i (.union a b) ctx = .ok t)
    (run : evalPlan p i ⟨t,.union a b⟩ inputs bags perms macs = .ok ys)
    (pathA : certifiedPath p d fuel a n key = some (d, origKey))
    (pathB : certifiedPath p d fuel b n key = some (d, origKey)) :
    Anchored p inputs ⟨t,ys,planDeps p i (.union a b) perms prior⟩ d n key origKey := by
  simp only [inferRaw] at check
  obtain ⟨tx,ha,check⟩ := ok_bind check
  obtain ⟨ty,hb,check⟩ := ok_bind check
  obtain ⟨_,names,check⟩ := ok_bind check
  obtain ⟨ufs,hufs,check⟩ := ok_bind check
  cases check
  obtain ⟨_,pa,rfl,ta,xa,va⟩ := parents a _ ha
  obtain ⟨_,pb,rfl,tb,xb,vb⟩ := parents b _ hb
  simp only [evalPlan,xa,xb] at run
  cases run
  simp only [require,beq_iff_eq] at names
  split at names <;> try contradiction
  rename_i sameNames
  have hlen : (prior a).ty.fields.length = (prior b).ty.fields.length := by
    rw [← ta,← tb] at sameNames
    simpa [TableTy.names] using congrArg List.length sameNames
  have outNames : (canonicalizeFields ufs).map Field.name = (prior a).ty.names := by
    rw [canonicalizeFields_names,union_field_names (by rw [← ta,← tb]; exact hlen) hufs,← ta]
    rfl
  have outNamesB : (canonicalizeFields ufs).map Field.name = (prior b).ty.names := by
    rw [outNames,ta,sameNames,← tb]
  have anchorA := va.recover d fuel n key origKey pathA
  have anchorB := vb.recover d fuel n key origKey pathB
  have unionDepL : ∀ (y : IndexedRow), y.2 < (prior a).rows.length → (prior a).rows[y.2]? = some y.1 →
      planDeps p i (.union a b) perms prior n y = (prior a).deps n (y.1,y.2) := by
    intro y lt hya
    have lta : y.2 < ((prior a).rows.zipIdx.map ((prior a).deps n)).length := by simpa using lt
    have gza : (prior a).rows.zipIdx[y.2]? = some (y.1,y.2) := by
      rw [List.getElem?_eq_getElem (by simpa using lt),List.getElem_zipIdx]
      have eqy : (prior a).rows[y.2]'lt = y.1 := Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans hya)
      simp [eqy]
    simp only [planDeps,atRow,List.getElem?_append_left lta,List.getElem?_map,gza,
      Option.map_some,Option.getD_some,id_eq]
  have unionDepR : ∀ (y : IndexedRow), (prior a).rows.length ≤ y.2 →
      (prior b).rows[y.2 - (prior a).rows.length]? = some y.1 →
      planDeps p i (.union a b) perms prior n y = (prior b).deps n (y.1,y.2 - (prior a).rows.length) := by
    intro y ge hyb
    have ltb : y.2 - (prior a).rows.length < (prior b).rows.length :=
      (List.getElem?_eq_some_iff.mp hyb).1
    have ge' : ((prior a).rows.zipIdx.map ((prior a).deps n)).length ≤ y.2 := by simpa using ge
    have gzb : (prior b).rows.zipIdx[y.2 - (prior a).rows.length]? = some (y.1,y.2 - (prior a).rows.length) := by
      rw [List.getElem?_eq_getElem (by simpa using ltb),List.getElem_zipIdx]
      have eqy : (prior b).rows[y.2 - (prior a).rows.length]'ltb = y.1 :=
        Option.some.inj ((List.getElem?_eq_getElem ltb).symm.trans hyb)
      simp [eqy]
    simp only [planDeps,atRow,List.getElem?_append_right ge',List.length_map,List.length_zipIdx,
      List.getElem?_map,gzb,Option.map_some,Option.getD_some,id_eq]
  constructor
  · intro y hy u hu
    dsimp only at hy hu
    have found : ((prior a).rows ++ (prior b).rows)[y.2]? = some y.1 := by
      simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hy).2
    by_cases lt : y.2 < (prior a).rows.length
    · have hya : (prior a).rows[y.2]? = some y.1 := by rwa [List.getElem?_append_left lt] at found
      have memA : (y.1,y.2) ∈ (prior a).rows.zipIdx :=
        List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.zero_le _,by simpa using hya⟩
      rw [unionDepL y lt hya] at hu
      exact anchorA.source (y.1,y.2) memA u hu
    · have ge : (prior a).rows.length ≤ y.2 := Nat.le_of_not_lt lt
      have hyb : (prior b).rows[y.2 - (prior a).rows.length]? = some y.1 := by
        rwa [List.getElem?_append_right ge] at found
      have memB : (y.1,y.2 - (prior a).rows.length) ∈ (prior b).rows.zipIdx :=
        List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.zero_le _,by simpa using hyb⟩
      rw [unionDepR y ge hyb] at hu
      exact anchorB.source _ memB u hu
  · intro y hy u
    dsimp only at hy ⊢
    have found : ((prior a).rows ++ (prior b).rows)[y.2]? = some y.1 := by
      simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hy).2
    by_cases lt : y.2 < (prior a).rows.length
    · have hya : (prior a).rows[y.2]? = some y.1 := by rwa [List.getElem?_append_left lt] at found
      have memA : (y.1,y.2) ∈ (prior a).rows.zipIdx :=
        List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.zero_le _,by simpa using hya⟩
      rw [unionDepL y lt hya]
      exact anchorA.single _ memA u
    · have ge : (prior a).rows.length ≤ y.2 := Nat.le_of_not_lt lt
      have hyb : (prior b).rows[y.2 - (prior a).rows.length]? = some y.1 := by
        rwa [List.getElem?_append_right ge] at found
      have memB : (y.1,y.2 - (prior a).rows.length) ∈ (prior b).rows.zipIdx :=
        List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.zero_le _,by simpa using hyb⟩
      rw [unionDepR y ge hyb]
      exact anchorB.single _ memB u
  · intro y hy u hu
    dsimp only at hy hu ⊢
    have found : ((prior a).rows ++ (prior b).rows)[y.2]? = some y.1 := by
      simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hy).2
    by_cases lt : y.2 < (prior a).rows.length
    · have hya : (prior a).rows[y.2]? = some y.1 := by rwa [List.getElem?_append_left lt] at found
      have memA : (y.1,y.2) ∈ (prior a).rows.zipIdx :=
        List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.zero_le _,by simpa using hya⟩
      rw [unionDepL y lt hya] at hu
      rw [TableTy.names,outNames]
      exact anchorA.bound _ memA u hu
    · have ge : (prior a).rows.length ≤ y.2 := Nat.le_of_not_lt lt
      have hyb : (prior b).rows[y.2 - (prior a).rows.length]? = some y.1 := by
        rwa [List.getElem?_append_right ge] at found
      have memB : (y.1,y.2 - (prior a).rows.length) ∈ (prior b).rows.zipIdx :=
        List.mem_zipIdx_iff_le_and_getElem?_sub.mpr ⟨Nat.zero_le _,by simpa using hyb⟩
      rw [unionDepR y ge hyb] at hu
      rw [TableTy.names,outNamesB]
      exact anchorB.bound _ memB u hu

end DanaCore
