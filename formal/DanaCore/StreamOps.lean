import DanaCore.StreamLineage

namespace DanaCore

theorem certifiedPath_le {p ctx d fuel j n key origKey} (checked : check p ctx = .ok ())
    (path : certifiedPath p d fuel j n key = some (d, origKey)) : d ≤ j := by
  induction fuel generalizing j n key with
  | zero => simp [certifiedPath] at path
  | succ fuel ih =>
    cases hq : p.plans[j]? with
    | none => simp [certifiedPath,hq] at path
    | some q =>
      obtain ⟨_,_,br⟩ := path_info hq path
      rcases br with ⟨s,hop,hintro,_⟩|⟨a,b,_,ha,_,pathA,_⟩|⟨k,m,key',_,hk,pathK⟩
      · have hq' : p.plans[j]? = some ⟨q.ty,.read s .ok⟩ := by rw [hq,← hop]
        have eq := read_intro_eq checked hq'
        rw [eq] at hintro
        exact Nat.le_of_eq (Option.some.inj hintro).symm
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih pathA) ha)
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih pathK) hk)

theorem redact_stream (j ns) : preservesStream (.redact j ns) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior checked plan _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hplan,lookup] at run; cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  have lt := prior_lt h
  let b := prior j
  let cell := fun (pair : String × Value) =>
    if ns.contains pair.1 then Value.mk ⟨.text,false⟩ (.text "[REDACTED]") else pair.2
  let outRows := b.rows.map fun x => (pq.ty.names.zip x).map cell
  have outLen : outRows.length = b.rows.length := by simp [outRows]
  have namesEq : (retain {pq.ty with fields := pq.ty.fields.map (fun f =>
      if ns.contains f.name then Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,tableOrigins pq.ty (readAncestors p i j) i⟩ .raw else f)}
      (pq.ty.names.filter (!ns.contains ·))).names = b.ty.names := by
    rw [retain_names,TableTy.names,List.map_map,ty]
    apply List.map_congr_left
    intro f _
    simp only [Function.comp_apply]
    split <;> rfl
  refine ⟨fun d s r u => (d = i ∧ s = 0 ∧ u = ⟨i,r.2⟩) ∨
    (∃ x, b.rows.zipIdx[r.2]? = some x ∧ Sj d s x u),?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf1
    have hgm : g ∈ b.ty.fields := ty ▸ hg
    by_cases hred : ns.contains g.name = true
    · simp only [hred,↓reduceIte,planDeps,baseOccurrence,List.mem_singleton] at hu
      subst hu
      refine ⟨⟨i,0,[]⟩,?_,rfl,.inl ⟨rfl,rfl,rfl⟩⟩
      simp only [hred,↓reduceIte,mem_orderedOrigins,List.mem_map]
      exact ⟨⟨i,0,[]⟩,tableOrigins_mem_self pq.ty (readAncestors p i j) i,by simp [subsetNames]⟩
    · simp only [hred,Bool.false_eq_true,↓reduceIte,planDeps,through] at nonadd hu
      obtain ⟨x,hx,hidx,_⟩ := indexed_origin (xs := b.rows.zipIdx) (by simp [b]) hr
      change (List.zipIdx (prior j).rows)[r.2]? = some x at hidx
      simp only [atRow,hidx,Option.map_some,Option.getD_some] at hu
      obtain ⟨o,ho,ep,hs⟩ := spec.1 g hgm nonadd x hx u hu
      have sps := retain_samePlanStreams (pq.ty.names.filter (!ns.contains ·)) g.grain
      obtain ⟨o',ho',ep',es'⟩ := sps.1 o ho
      refine ⟨o',?_,ep'.trans ep,.inr ⟨x,hidx,by rwa [ep',es']⟩⟩
      simpa only [hred,Bool.false_eq_true,↓reduceIte] using ho'
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 hs1 hs2
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf1
    have hgm : g ∈ b.ty.fields := ty ▸ hg
    by_cases hred : ns.contains g.name = true
    · simp only [hred,↓reduceIte,planDeps,baseOccurrence,List.mem_singleton] at hu1
      subst hu1
      rcases hs1 with h1|⟨x1,hx1,h1⟩
      · rcases hs2 with h2|⟨x2,hx2,h2⟩
        · exact zipIdx_eq_of_snd hr1 hr2 (congrArg Occurrence.index (h1.2.2.symm.trans h2.2.2))
        · have bnd := (spec.2.2.2 _ _ _ _ (List.mem_of_getElem? hx2) h2).1
          rw [← equ] at bnd; dsimp only at bnd; omega
      · have bnd := (spec.2.2.2 _ _ _ _ (List.mem_of_getElem? hx1) h1).1
        rw [← equ] at bnd; dsimp only at bnd; omega
    · simp only [hred,Bool.false_eq_true,↓reduceIte,planDeps,through] at cur coh ho hu1
      have sps := retain_samePlanStreams (pq.ty.names.filter (!ns.contains ·)) g.grain
      obtain ⟨og,hog,epg,esg⟩ := sps.2 o ho
      have cohg := coherentOrigins_of_samePlanStreams sps coh
      rcases hs1 with h1|⟨x1,hx1,h1⟩
      · rcases hs2 with h2|⟨x2,hx2,h2⟩
        · exact zipIdx_eq_of_snd hr1 hr2 (congrArg Occurrence.index (h1.2.2.symm.trans h2.2.2))
        · have b2 := (spec.2.2.2 _ _ _ _ (List.mem_of_getElem? hx2) h2).1
          rw [h1.1] at b2; omega
      · rcases hs2 with h2|⟨x2,hx2,h2⟩
        · have b1 := (spec.2.2.2 _ _ _ _ (List.mem_of_getElem? hx1) h1).1
          rw [h2.1] at b1; omega
        · have hx1' : (List.zipIdx (prior j).rows)[r1.2]? = some x1 := hx1
          simp only [atRow,hx1',Option.map_some,Option.getD_some] at hu1
          have eqx := spec.2.1 g hgm cur cohg og hog x1 (List.mem_of_getElem? hx1)
            x2 (List.mem_of_getElem? hx2) u (equ.trans epg.symm) hu1
            (by rwa [epg,esg]) (by rwa [epg,esg])
          subst eqx
          exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj (zipIdx_nodup _) hx1 hx2)
  · intro f hf nonadd coh d fuel key origKey path o ho r hr u equ hs
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
      · cases hop
      · cases hop
      · simp only [recoveryParent] at hrec
        split at hrec <;> try contradiction
        rename_i safe; cases hrec; simp at safe
        have dle := certifiedPath_le checked path'
        obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf1
        have hgm : g ∈ b.ty.fields := ty ▸ hg
        have gnot : ns.contains g.name = false := by
          cases hc : ns.contains g.name with
          | false => rfl
          | true =>
            have hnm : (if ns.contains g.name then Field.mk g.name ⟨.text,false⟩ bottom ⟨.current,tableOrigins pq.ty (readAncestors p i j) i⟩ .raw else g).name = g.name := by
              simp only [hc,↓reduceIte]
            rw [hnm] at safe
            exact False.elim (safe.1 (List.contains_iff_mem.mp hc))
        simp only [gnot,Bool.false_eq_true,↓reduceIte] at nonadd coh ho path'
        have sps := retain_samePlanStreams (pq.ty.names.filter (!ns.contains ·)) g.grain
        obtain ⟨og,hog,_,esg⟩ := sps.2 o ho
        have cohg := coherentOrigins_of_samePlanStreams sps coh
        rcases hs with h1|⟨x,hx,hs⟩
        · have := h1.1; omega
        · obtain ⟨st,rows,srcRow,hread,hsrc,hpx⟩ := spec.2.2.1 g hgm nonadd cohg d fuel key origKey
            path' og hog x (List.mem_of_getElem? hx) u equ (by rwa [esg])
          have ltx : r.2 < b.rows.length := by have := (List.getElem?_eq_some_iff.mp hx).1; simpa [b] using this
          have eqx : x = (b.rows[r.2]'ltx,r.2) := by
            rw [List.getElem?_eq_getElem (by simpa [b] using ltx),List.getElem_zipIdx] at hx
            simpa using (Option.some.inj hx).symm
          have rf : outRows[r.2]? = some r.1 := by
            have := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
            simpa only [outRows,b,cell,Nat.sub_zero] using this
          have eqr : r.1 = (b.ty.names.zip x.1).map cell := by
            simp only [outRows,List.getElem?_map,List.getElem?_eq_getElem ltx,Option.map_some,Option.some.injEq] at rf
            rw [← rf,eqx,ty]
          refine ⟨st,rows,srcRow,hread,hsrc,(project_eq_congr ?_).trans hpx⟩
          intro m hm
          rw [eqr,namesEq]
          apply lookup_cells (row_width (valid.keys.1.2 _ (indexed_mem (List.mem_of_getElem? hx)))) (pure_map _ cell)
          simp [cell,safe.2 m hm]
  · intro d s r u _ hs
    rcases hs with h1|⟨x,hx,hs⟩
    · exact ⟨Nat.le_of_eq h1.1,fun _ => h1.2⟩
    · have bnd := (spec.2.2.2 d s x u (List.mem_of_getElem? hx) hs).1
      exact ⟨by omega,fun eq => by omega⟩

theorem derive_stream (j xs) : preservesStream (.derive j xs) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior checked plan _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  unfold deriveType at check
  obtain ⟨_,hvalid,check⟩ := ok_bind check
  obtain ⟨dfs,hfields,check⟩ := ok_bind check
  cases check
  simp [require] at hvalid
  simp only [evalPlan,hplan,lookup,← ty,retain_names] at run
  obtain ⟨_,e1,run⟩ := ok_bind run; cases e1
  obtain ⟨_,e2,run⟩ := ok_bind run; cases e2
  obtain ⟨Sj,spec⟩ := valid.stream
  have lt := prior_lt h
  let b := prior j
  have size : ys.length = b.rows.length := mapped_size run
  refine ⟨fun d s r u => (d = i ∧ s = 0 ∧ u = ⟨i,r.2⟩) ∨
    (∃ x, b.rows.zipIdx[r.2]? = some x ∧ Sj d s x u),?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    obtain ⟨n,_,hassign⟩ := mapped_ok hfields f1 hf1
    have hnm := assigned_name hassign
    obtain ⟨x,hx,hidx,_⟩ := indexed_origin (xs := b.rows.zipIdx) (by simpa [b] using size) hr
    change (List.zipIdx (prior j).rows)[r.2]? = some x at hidx
    simp only [planDeps,assignedDeps,hnm,atRow,hidx,Option.map_some,Option.getD_some] at hu
    have sps := retain_samePlanStreams (b.ty.names.filter fun n => ((xs.lookup n).map (identityAssignment n)).getD true) f1.grain
    unfold assignedField at hassign
    cases hlu : xs.lookup n <;> rw [hlu] at hassign
    · dsimp only at hassign
      unfold TableTy.lookup at hassign
      cases hfd : b.ty.fields.find? (·.name == n) with
      | none => rw [hfd] at hassign; cases hassign
      | some g =>
        rw [hfd] at hassign; injection hassign with hgf; subst hgf
        simp only [hlu] at hu
        have gn : g.name = n := by simpa using List.find?_some hfd
        obtain ⟨o,ho,ep,hs⟩ := spec.1 g (List.mem_of_find?_eq_some hfd) nonadd x hx u (gn.symm ▸ hu)
        obtain ⟨o',ho',ep',es'⟩ := sps.1 o ho
        exact ⟨o',ho',ep'.trans ep,.inr ⟨x,hidx,by rwa [ep',es']⟩⟩
    · rename_i e
      have emem : (n,e) ∈ xs := by obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hlu; simp [eq]
      have ev := hvalid.2.2 n e emem
      dsimp only at hassign
      simp only [hlu] at hu
      split at hassign
      · rename_i hid
        rw [ite_eq_left hid] at hu
        obtain ⟨old,hold,hassign⟩ := ok_bind hassign; cases hassign
        unfold TableTy.lookup at hold
        cases hfd : b.ty.fields.find? (·.name == n) with
        | none => rw [hfd] at hold; cases hold
        | some g =>
          rw [hfd] at hold; injection hold with hgo; subst hgo
          have gn : g.name = n := by simpa using List.find?_some hfd
          obtain ⟨o,ho,ep,hs⟩ := spec.1 g (List.mem_of_find?_eq_some hfd) nonadd x hx u (gn.symm ▸ hu)
          obtain ⟨o',ho',ep',es'⟩ := sps.1 o ho
          exact ⟨o',ho',ep'.trans ep,.inr ⟨x,hidx,by rwa [ep',es']⟩⟩
      · rename_i hnot
        rw [ite_eq_right hnot] at hu
        obtain ⟨ety,el,ef,eg,eterm⟩ := e
        cases hassign
        cases hempty : eg.origins.isEmpty with
        | true =>
          simp only [materialized,Expr.grain,hempty,↓reduceIte,baseOccurrence,List.mem_singleton] at hu
          subst hu
          obtain ⟨o',ho',ep',es'⟩ := sps.1 ⟨i,0,[]⟩ (by simp [Expr.grain,hempty,tableOrigins_mem_self])
          have hxsnd : x.2 = r.2 := by
            have hlt := (List.getElem?_eq_some_iff.mp hidx).1
            rw [List.getElem?_eq_getElem hlt,List.getElem_zipIdx] at hidx
            simpa using (congrArg Prod.snd (Option.some.inj hidx)).symm
          exact ⟨o',ho',ep',.inl ⟨ep',es',congrArg (Occurrence.mk i) hxsnd⟩⟩
        | false =>
          simp only [materialized,Expr.grain,hempty,Bool.false_eq_true,↓reduceIte] at hu
          simp only [Expr.grain,hempty,Bool.false_eq_true,↓reduceIte] at nonadd sps
          obtain ⟨m,g,hfd,gnon,_,gsub,hdep⟩ := expression_leaf (.e ety el ef eg eterm) ev nonadd hu
          have gn : g.name = m := by have e := List.find?_some hfd; exact beq_iff_eq.mp e
          obtain ⟨o,ho,ep,hs⟩ := spec.1 g (List.mem_of_find?_eq_some hfd) gnon x hx u (gn.symm ▸ hdep)
          obtain ⟨o',ho',ep',es'⟩ := sps.1 o (gsub o ho)
          exact ⟨o',by simpa only [Expr.grain,hempty,Bool.false_eq_true,↓reduceIte] using ho',ep'.trans ep,.inr ⟨x,hidx,by rwa [ep',es']⟩⟩
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 hs1 hs2
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    obtain ⟨n,_,hassign⟩ := mapped_ok hfields f1 hf1
    have hnm := assigned_name hassign
    have sps := retain_samePlanStreams (b.ty.names.filter fun n => ((xs.lookup n).map (identityAssignment n)).getD true) f1.grain
    obtain ⟨o1,ho1,ep1,es1⟩ := sps.2 o ho
    have coh1 := coherentOrigins_of_samePlanStreams sps coh
    rcases hs1 with h1|⟨x1,hx1,h1⟩
    · rcases hs2 with h2|⟨x2,hx2,h2⟩
      · exact zipIdx_eq_of_snd hr1 hr2 (congrArg Occurrence.index (h1.2.2.symm.trans h2.2.2))
      · have b2 := (spec.2.2.2 _ _ _ _ (List.mem_of_getElem? hx2) h2).1
        rw [h1.1] at b2; omega
    · rcases hs2 with h2|⟨x2,hx2,h2⟩
      · have b1 := (spec.2.2.2 _ _ _ _ (List.mem_of_getElem? hx1) h1).1
        rw [h2.1] at b1; omega
      · have b1 := (spec.2.2.2 _ _ _ _ (List.mem_of_getElem? hx1) h1).1
        have hx1' : (List.zipIdx (prior j).rows)[r1.2]? = some x1 := hx1
        simp only [planDeps,assignedDeps,hnm,atRow,hx1',Option.map_some,Option.getD_some] at hu1
        unfold assignedField at hassign
        cases hlu : xs.lookup n <;> rw [hlu] at hassign
        · dsimp only at hassign
          unfold TableTy.lookup at hassign
          cases hfd : b.ty.fields.find? (·.name == n) with
          | none => rw [hfd] at hassign; cases hassign
          | some g =>
            rw [hfd] at hassign; injection hassign with hgf; subst hgf
            simp only [hlu] at hu1
            have gn : g.name = n := by simpa using List.find?_some hfd
            have eqx := spec.2.1 g (List.mem_of_find?_eq_some hfd) cur coh1 o1 ho1
              x1 (List.mem_of_getElem? hx1) x2 (List.mem_of_getElem? hx2) u (equ.trans ep1.symm) (gn.symm ▸ hu1)
              (by rwa [ep1,es1]) (by rwa [ep1,es1])
            subst eqx
            exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj (zipIdx_nodup _) hx1 hx2)
        · rename_i e
          have emem : (n,e) ∈ xs := by obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hlu; simp [eq]
          have ev := hvalid.2.2 n e emem
          dsimp only at hassign
          simp only [hlu] at hu1
          split at hassign
          · rename_i hid
            rw [ite_eq_left hid] at hu1
            obtain ⟨old,hold,hassign⟩ := ok_bind hassign; cases hassign
            unfold TableTy.lookup at hold
            cases hfd : b.ty.fields.find? (·.name == n) with
            | none => rw [hfd] at hold; cases hold
            | some g =>
              rw [hfd] at hold; injection hold with hgo; subst hgo
              have gn : g.name = n := by simpa using List.find?_some hfd
              have eqx := spec.2.1 g (List.mem_of_find?_eq_some hfd) cur coh1 o1 ho1
                x1 (List.mem_of_getElem? hx1) x2 (List.mem_of_getElem? hx2) u (equ.trans ep1.symm) (gn.symm ▸ hu1)
                (by rwa [ep1,es1]) (by rwa [ep1,es1])
              subst eqx
              exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj (zipIdx_nodup _) hx1 hx2)
          · rename_i hnot
            rw [ite_eq_right hnot] at hu1
            obtain ⟨ety,el,ef,eg,eterm⟩ := e
            cases hassign
            cases hempty : eg.origins.isEmpty with
            | true =>
              simp only [materialized,Expr.grain,hempty,↓reduceIte,baseOccurrence,List.mem_singleton] at hu1
              subst hu1
              rw [← equ] at b1; dsimp only at b1; omega
            | false =>
              simp only [materialized,Expr.grain,hempty,Bool.false_eq_true,↓reduceIte] at hu1
              simp only [Expr.grain,hempty,Bool.false_eq_true,↓reduceIte] at cur coh1 ho1
              have nonadd : (Expr.e ety el ef eg eterm).grain.risk ≠ .nonAdditive := by
                change eg.risk ≠ .nonAdditive; rw [cur]; decide
              obtain ⟨m,g,hfd,gnon,gcur,gsub,hdep⟩ := expression_leaf (.e ety el ef eg eterm) ev nonadd hu1
              have gn : g.name = m := by have e := List.find?_some hfd; exact beq_iff_eq.mp e
              obtain ⟨og,hog,epg,hsg⟩ := spec.1 g (List.mem_of_find?_eq_some hfd) gnon x1 (List.mem_of_getElem? hx1) u (gn.symm ▸ hdep)
              have esg : og.stream = o1.stream :=
                coherentOrigins_iff.mp coh1 og (gsub og hog) o1 ho1 (epg.trans (equ.trans ep1.symm))
              have cohg := coherentOrigins_subset gsub coh1
              have eqx := spec.2.1 g (List.mem_of_find?_eq_some hfd) (gcur cur) cohg og hog
                x1 (List.mem_of_getElem? hx1) x2 (List.mem_of_getElem? hx2) u epg.symm (gn.symm ▸ hdep)
                hsg (by rw [epg,equ,esg,es1]; exact h2)
              subst eqx
              exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj (zipIdx_nodup _) hx1 hx2)
  · intro f hf nonadd coh d fuel key origKey path o ho r hr u equ hs
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
      · cases hop
      · cases hop
      · simp only [recoveryParent] at hrec
        split at hrec <;> try contradiction
        rename_i intact
        have link : j' = j ∧ k = key ∧ (xs.lookup f.name = none ∧ m = f.name ∨
            ∃ ty l fl g, xs.lookup f.name = some (.e ty l fl g (.field m))) := by
          split at hrec <;> try contradiction
          · cases hrec; exact ⟨rfl,rfl,.inl ⟨by assumption,rfl⟩⟩
          · cases hrec; exact ⟨rfl,rfl,.inr ⟨_,_,_,_,by assumption⟩⟩
        obtain ⟨rfl,eqk,alias⟩ := link
        subst eqk
        have dle := certifiedPath_le checked path'
        obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
        obtain ⟨n,_,hassign⟩ := mapped_ok hfields f1 hf1
        have hnm := assigned_name hassign
        have sps := retain_samePlanStreams (b.ty.names.filter fun n => ((xs.lookup n).map (identityAssignment n)).getD true) f1.grain
        obtain ⟨o1,ho1,_,es1⟩ := sps.2 o ho
        have coh1 := coherentOrigins_of_samePlanStreams sps coh
        have keep : k ⊆ b.ty.names := by
          cases fuel <;> try contradiction
          rw [ty]; exact (path_info hplan path').1
        have ginfo : ∃ g ∈ b.ty.fields, g.name = m ∧ g.grain = f1.grain := by
          rcases alias with ⟨hlu,rfl⟩|⟨ty',l',fl',g',hlu⟩
          · rw [hnm] at hlu
            unfold assignedField at hassign; rw [hlu] at hassign; dsimp only at hassign
            unfold TableTy.lookup at hassign
            cases hfd : b.ty.fields.find? (·.name == n) with
            | none => rw [hfd] at hassign; cases hassign
            | some g =>
              rw [hfd] at hassign; injection hassign with hgf; subst hgf
              exact ⟨g,List.mem_of_find?_eq_some hfd,rfl,rfl⟩
          · rw [hnm] at hlu
            have emem : (n,Expr.e ty' l' fl' g' (.field m)) ∈ xs := by
              obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hlu; simp [eq]
            have ev := hvalid.2.2 n _ emem
            have hfd_ex : ∃ g, b.ty.fields.find? (·.name == m) = some g ∧ g.grain.origins ≠ [] := by
              cases fuel <;> try contradiction
              rw [ty]; exact (path_info hplan path').2.1
            obtain ⟨g,hfd,hne⟩ := hfd_ex
            have ann := (child_checks ev).1
            change List.find? (fun x => x.name == m) (prior j').ty.fields = some g at hfd
            simp only [annotations,Id.run,Pure.pure,hfd] at ann
            injection ann with _ ann2
            injection ann2 with _ hge
            subst hge
            unfold assignedField at hassign; rw [hlu] at hassign; dsimp only at hassign
            split at hassign
            · rename_i hid
              have eqmn : m = n := by simpa [identityAssignment] using hid
              subst eqmn
              obtain ⟨old,hold,hassign⟩ := ok_bind hassign; cases hassign
              unfold TableTy.lookup at hold; rw [hfd] at hold; injection hold with hgo; subst hgo
              exact ⟨g,List.mem_of_find?_eq_some hfd,by have e := List.find?_some hfd; exact beq_iff_eq.mp e,rfl⟩
            · cases hassign
              have hne' : g.grain.origins.isEmpty = false := by cases ho' : g.grain.origins <;> simp_all
              exact ⟨g,List.mem_of_find?_eq_some hfd,by have e := List.find?_some hfd; exact beq_iff_eq.mp e,by simp [Expr.grain,hne']⟩
        obtain ⟨g,hgm,gnm,ggr⟩ := ginfo
        rcases hs with h1|⟨x,hx,hs⟩
        · have := h1.1; omega
        · obtain ⟨st,rows,srcRow,hread,hsrc,hpx⟩ := spec.2.2.1 g hgm (ggr.symm ▸ nonadd) (ggr ▸ coh1)
            d fuel k origKey (gnm.symm ▸ path') o1 (ggr ▸ ho1) x (List.mem_of_getElem? hx) u equ (by rwa [es1])
          have ltx : r.2 < b.rows.length := by have := (List.getElem?_eq_some_iff.mp hx).1; simpa [b] using this
          have eqx : x = (b.rows[r.2]'ltx,r.2) := by
            rw [List.getElem?_eq_getElem (by simpa [b] using ltx),List.getElem_zipIdx] at hx
            simpa using (Option.some.inj hx).symm
          have found : b.rows[r.2]? = some x.1 := by rw [eqx]; exact List.getElem?_eq_getElem ltx
          have out : ys[r.2]? = some r.1 := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
          have eval := mapped_index run _ _ _ found out
          obtain ⟨updates,values,eval⟩ := ok_bind eval
          have eqr := Except.ok.inj eval
          rw [← eqr]
          refine ⟨st,rows,srcRow,hread,hsrc,(project_eq_congr ?_).trans hpx⟩
          intro s hs
          rw [retain_names]
          exact derived_lookup (valid.keys.1.2 _ (indexed_mem (List.mem_of_getElem? hx)))
            (fun z hz => hvalid.2.2 z.1 z.2 hz) hfields values (keep hs)
            (List.all_eq_true.mp intact s hs)
  · intro d s r u _ hs
    rcases hs with h1|⟨x,hx,hs⟩
    · exact ⟨Nat.le_of_eq h1.1,fun _ => h1.2⟩
    · have bnd := (spec.2.2.2 d s x u (List.mem_of_getElem? hx) hs).1
      exact ⟨by omega,fun eq => by omega⟩

end DanaCore
