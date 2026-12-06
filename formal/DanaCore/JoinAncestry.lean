import DanaCore.ExpansionAncestry

namespace DanaCore

theorem right_key_agrees {a b : AnnotatedBag} {kind ns key x y z w}
    (ta : typedBag a.ty a.rows) (tb : typedBag b.ty b.rows)
    (unique : (a.ty.names ++ extraNames b.ty ns).Nodup)
    (la : ns ⊆ a.ty.names) (lb : ns ⊆ b.ty.names) (keep : key ⊆ b.ty.names)
    (hx : (x,some y) ∈ matchRows kind a.ty b.ty ns a.rows b.rows)
    (hz : (z,some w) ∈ matchRows kind a.ty b.ty ns a.rows b.rows)
    (agree : agrees b.ty.names key y w) (m) (hm : m ∈ key) :
    let names := a.ty.names ++ extraNames b.ty ns
    (names.zip (joined kind b.ty ns x.1 (some y.1))).lookup m =
      (names.zip (joined kind b.ty ns z.1 (some w.1))).lookup m := by
  obtain ⟨hy,xy⟩ := (match_members hx).2 y rfl
  obtain ⟨hw,zw⟩ := (match_members hz).2 w rfl
  have tx := ta.2 _ (indexed_mem (match_members hx).1)
  have tz := ta.2 _ (indexed_mem (match_members hz).1)
  have ty := tb.2 _ (indexed_mem hy)
  have tw := tb.2 _ (indexed_mem hw)
  dsimp only
  by_cases mem : m ∈ ns
  · obtain ⟨_,ex⟩ := joined_prefix kind b.ty ns x.1 (some y.1)
    obtain ⟨_,ez⟩ := joined_prefix kind b.ty ns z.1 (some w.1)
    rw [ex,ez,lookup_prefix (row_width tx) (la mem),lookup_prefix (row_width tz) (la mem),
      matched_lookup tx ty la lb xy mem,matched_lookup tz tw la lb zw mem,agree m hm]
  have extra : m ∈ extraNames b.ty ns := List.mem_filter.mpr ⟨keep hm,by simp [mem]⟩
  rw [right_lookup kind tx ty unique extra,right_lookup kind tz tw unique extra,agree m hm]

theorem join_anchor (kind a b ns) : preservesAnchor (.join kind a b ns) := by
  intro p i ctx t inputs bags perms macs ys prior d fuel n key j m k parents typed check run mem _ next path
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
    rintro ⟨x,y⟩ hx _ ex ⟨z,w⟩ hz _ ez agree s hs
    cases ex; cases ez
    obtain ⟨_,eq⟩ := joined_prefix kind (prior b).ty ns x.1 (y.map Prod.fst)
    obtain ⟨_,eq'⟩ := joined_prefix kind (prior b).ty ns z.1 (w.map Prod.fst)
    have names (l) : ∃ more, (joinFields kind (prior a).ty (prior b).ty ns l).map Field.name =
        (prior a).ty.names ++ more := by
      by_cases ordinary : kind ≠ .semi ∧ kind ≠ .anti
      · exact ⟨_,join_names ordinary⟩
      by_cases h : kind = .semi
      · subst kind; exact ⟨[],by simp [joinFields,TableTy.names]⟩
      have e : kind = .anti := by grind
      subst kind; exact ⟨[],by simp [joinFields,TableTy.names]⟩
    simp only [TableTy.names]
    generalize label : Label.join _ _ = l
    obtain ⟨_,e⟩ := names l
    rw [e,eq,eq',lookup_prefix (row_width (tx.2 _ (indexed_mem (match_members hx).1))) (keep hs),
      lookup_prefix (row_width (tx.2 _ (indexed_mem (match_members hz).1))) (keep hs)]
    exact agree s hs
  rw [ite_eq_right left] at next
  cases next
  obtain ⟨_,_,_,keep,_,anchor⟩ := parent_anchor parents hb path
  have ordinary : kind ≠ .semi ∧ kind ≠ .anti := by
    constructor <;> rintro rfl <;> exact left (List.contains_iff_mem.mpr mem)
  have unique := typed.1
  simp only [TableTy.names,join_names ordinary] at unique
  apply projected_anchor anchor _ erase Prod.snd
  · simp only [planDeps,joinDeps,ite_eq_right left]; rfl
  · rintro ⟨x,y⟩ h w e; exact ((match_members h).2 w e).1
  rintro ⟨x,y⟩ hx u ex ⟨z,w⟩ hz v ez agree s hs
  change y = some u at ex
  change w = some v at ez
  subst y w
  simp only [TableTy.names,join_names ordinary]
  exact right_key_agrees va.keys.1 vb.keys.1 unique (label_names la) (label_names lb) keep hx hz agree s hs

end DanaCore
