import DanaCore.StreamOps

namespace DanaCore

theorem longer_stream (j cols name value) : preservesStream (.longer j cols name value) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior checked plan _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  unfold longerType at check
  split at check <;> try contradiction
  obtain ⟨first,_,check⟩ := ok_bind check
  obtain ⟨stacked,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨cl,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hplan,lookup,← ty] at run; cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  have lt := prior_lt h
  let b := prior j
  let kept := b.ty.names.filter (!cols.contains ·)
  let copies := b.rows.zipIdx.flatMap fun x => cols.map (x,·)
  let render := fun z : IndexedRow × String =>
    project b.ty.names kept z.1.1 ++ [stackedName z.2] ++ project b.ty.names [z.2] z.1.1
  have erase : copies.map render = longer b.ty cols b.rows := by
    unfold copies longer
    rw [List.map_flatMap]
    have eq : b.rows.zipIdx.map Prod.fst = b.rows := by simp
    conv => rhs; rw [← eq]
    rw [List.flatMap_map]
    simp [Function.comp_def,render,kept,stackedName]
  have size : (longer b.ty cols b.rows).length = copies.length := by
    rw [← erase,List.length_map]
  have source : ∀ z ∈ copies, z.1 ∈ b.rows.zipIdx := by
    intro z hz
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    exact hx
  let vg := stacked.foldl (fun g f => g.merge f.grain) {first.grain with risk := .nonAdditive}
  have nonadd_v : vg.risk = .nonAdditive := by
    have aux : ∀ (g : ColGrain) (fs : List Field), g.risk = .nonAdditive →
        (fs.foldl (fun a f => a.merge f.grain) g).risk = .nonAdditive := by
      intro g fs hg
      induction fs generalizing g with
      | nil => exact hg
      | cons f fs ih => exact ih _ (by simp [ColGrain.merge,hg,worst])
    exact aux _ stacked rfl
  have keptNames : (b.ty.fields.filter fun f => !cols.contains f.name).map Field.name = kept := by
    simp [kept,TableTy.names,List.filter_map,Function.comp_def]
  let out := retain {b.ty with fields := (b.ty.fields.filter fun f => !cols.contains f.name).map (fun f => {f with grain := f.grain.fan}) ++
      [⟨name,⟨.text,false⟩,bottom,⟨.current,tableOrigins b.ty (readAncestors p i j) i⟩,.raw⟩,⟨value,first.ty,cl,vg,.raw⟩]}
      (((b.ty.fields.filter fun f => !cols.contains f.name).map (fun f => {f with grain := f.grain.fan})).map Field.name)
  have outNames : out.names = kept ++ [name,value] := by
    dsimp only [out]
    rw [retain_names]
    simp only [TableTy.names,List.map_append,List.map_map,Function.comp_def,keptNames]
    rfl
  have nameNotKept : name ∉ kept := by
    have nd := typed.1
    change (retain _ _).names.Nodup at nd
    rw [outNames] at nd
    intro hm
    exact (List.nodup_append.mp nd).2.2 _ hm _ List.mem_cons_self rfl
  have valNotKept : value ∉ kept := by
    have nd := typed.1
    change (retain _ _).names.Nodup at nd
    rw [outNames] at nd
    intro hm
    exact (List.nodup_append.mp nd).2.2 _ hm _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  refine ⟨fun d s r u => (d = i ∧ s = 0 ∧ u = ⟨i,r.2⟩) ∨
    (∃ z, copies[r.2]? = some z ∧ Sj d s z.1 u),?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    have sps := retain_samePlanStreams (((b.ty.fields.filter fun f => !cols.contains f.name).map (fun f => {f with grain := f.grain.fan})).map Field.name) f1.grain
    rcases List.mem_append.mp hf1 with h1|h1
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h1
      have gmem : g.name ∈ kept := keptNames ▸ List.mem_map_of_mem hg
      have ne1 : (g.name == name) = false := beq_eq_false_iff_ne.mpr (fun eq => nameNotKept (eq ▸ gmem))
      have ne2 : (g.name == value) = false := beq_eq_false_iff_ne.mpr (fun eq => valNotKept (eq ▸ gmem))
      have gnon : g.grain.risk ≠ .nonAdditive := by
        intro bad; exact nonadd (by simp [ColGrain.fan,bad,worst])
      obtain ⟨z,hz,hidx,_⟩ := indexed_origin size hr
      have hidx' : (List.flatMap (fun x => List.map (fun c => (x,c)) cols) (List.zipIdx (prior j).rows))[r.2]? = some z := hidx
      simp only [planDeps,longerDeps,ne1,Bool.false_eq_true,↓reduceIte,atRow,hidx',
        Option.map_some,Option.getD_some,ne2] at hu
      obtain ⟨o,ho,ep,hs⟩ := spec.1 g (List.mem_filter.mp hg).1 gnon z.1 (source z hz) u hu
      obtain ⟨o',ho',ep',es'⟩ := sps.1 o ho
      exact ⟨o',ho',ep'.trans ep,.inr ⟨z,hidx,by rwa [ep',es']⟩⟩
    · rcases List.mem_cons.mp h1 with rfl|h1
      · simp only [planDeps,longerDeps,beq_self_eq_true,↓reduceIte,baseOccurrence,List.mem_singleton] at hu
        subst hu
        obtain ⟨o',ho',ep',es'⟩ := sps.1 ⟨i,0,[]⟩ (tableOrigins_mem_self b.ty (readAncestors p i j) i)
        exact ⟨o',ho',ep',.inl ⟨ep',es',rfl⟩⟩
      · cases List.mem_singleton.mp h1
        exact False.elim (nonadd nonadd_v)
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 hs1 hs2
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hf1 with h1|h1
    · obtain ⟨g,_,rfl⟩ := List.mem_map.mp h1
      exact False.elim (fan_inactive _ cur)
    · rcases List.mem_cons.mp h1 with rfl|h1
      · simp only [planDeps,longerDeps,beq_self_eq_true,↓reduceIte,baseOccurrence,List.mem_singleton] at hu1
        subst hu1
        rcases hs1 with h1|⟨z1,hz1,h1⟩
        · rcases hs2 with h2|⟨z2,hz2,h2⟩
          · exact zipIdx_eq_of_snd hr1 hr2 (congrArg Occurrence.index (h1.2.2.symm.trans h2.2.2))
          · have b2 := (spec.2.2.2 _ _ _ _ (source z2 (List.mem_of_getElem? hz2)) h2).1
            rw [← equ] at b2; dsimp only at b2; omega
        · have b1 := (spec.2.2.2 _ _ _ _ (source z1 (List.mem_of_getElem? hz1)) h1).1
          rw [← equ] at b1; dsimp only at b1; omega
      · cases List.mem_singleton.mp h1
        exact False.elim (Risk.noConfusion (nonadd_v.symm.trans cur))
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
        have keep : key ⊆ b.ty.names := by
          cases fuel <;> try contradiction
          rw [ty]; exact (path_info hplan path').1
        rcases List.mem_append.mp hf1 with h1|h1
        · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h1
          have gnon : g.grain.risk ≠ .nonAdditive := by
            intro bad; exact nonadd (by simp [ColGrain.fan,bad,worst])
          have sps := retain_samePlanStreams (((b.ty.fields.filter fun f => !cols.contains f.name).map (fun f => {f with grain := f.grain.fan})).map Field.name) g.grain.fan
          obtain ⟨og,hog,_,esg⟩ := sps.2 o ho
          have cohg := coherentOrigins_of_samePlanStreams sps coh
          rcases hs with h1|⟨z,hz,hs⟩
          · have := h1.1; omega
          · obtain ⟨st,rows,srcRow,hread,hsrc,hpx⟩ := spec.2.2.1 g (List.mem_filter.mp hg).1 gnon cohg
              d fuel key origKey path' og hog z.1 (source z (List.mem_of_getElem? hz)) u equ (by rwa [esg])
            have rf : (longer b.ty cols b.rows)[r.2]? = some r.1 := by
              simpa [b] using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
            have eqr : r.1 = render z := by
              rw [← erase,List.getElem?_map,hz] at rf
              exact (Option.some.inj rf).symm
            refine ⟨st,rows,srcRow,hread,hsrc,(project_eq_congr ?_).trans hpx⟩
            intro s hs'
            have mem : s ∈ kept := List.mem_filter.mpr ⟨keep hs',by simp [safe.2 s hs']⟩
            have row := valid.keys.1.2 _ (indexed_mem (source z (List.mem_of_getElem? hz)))
            have ksize : (project b.ty.names kept z.1.1).length = kept.length := by
              simpa [kept,b,TableTy.names,List.filter_map,Function.comp_def] using
                (filtered_projection _ _ (!cols.contains ·) valid.keys.1.1 row).1
            change List.lookup s (out.names.zip r.1) = List.lookup s (b.ty.names.zip z.1.1)
            rw [eqr,outNames]
            unfold render
            rw [List.append_assoc,lookup_prefix ksize mem]
            exact lookup_project (row_width row) (fun _ h' => (List.mem_filter.mp h').1) mem
        · rcases List.mem_cons.mp h1 with rfl|h1
          · exact False.elim (safe.1.1 rfl)
          · cases List.mem_singleton.mp h1
            exact False.elim (safe.1.2 rfl)
  · intro d s r u _ hs
    rcases hs with h1|⟨z,hz,hs⟩
    · exact ⟨Nat.le_of_eq h1.1,fun _ => h1.2⟩
    · have bnd := (spec.2.2.2 d s z.1 u (source z (List.mem_of_getElem? hz)) hs).1
      exact ⟨by omega,fun eq => by omega⟩

theorem wider_stream (j n v cols) : preservesStream (.wider j n v cols) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  unfold widerType at check
  obtain ⟨nf,_,check⟩ := ok_bind check
  obtain ⟨vf,hvf,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hplan,lookup,← ty] at run
  obtain ⟨_,e1,run⟩ := ok_bind run; cases e1
  obtain ⟨_,e2,run⟩ := ok_bind run; cases e2
  unfold wider at run
  repeat obtain ⟨_,_,run⟩ := ok_bind run
  cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  have lt := prior_lt h
  let b := prior j
  let keep := b.ty.names.filter (fun x => x != n && x != v)
  let keys := firstPer id (b.rows.map (project b.ty.names keep))
  have keysNd : keys.Nodup := by
    have := first_keys id (b.rows.map (project b.ty.names keep))
    simpa [keys] using this
  have vmem : vf ∈ b.ty.fields := by
    unfold TableTy.lookup at hvf
    cases hfd : b.ty.fields.find? (·.name == v) with
    | none => rw [hfd] at hvf; cases hvf
    | some vf' => rw [hfd] at hvf; injection hvf with e; subst e; exact List.mem_of_find?_eq_some hfd
  have vname : vf.name = v := by
    unfold TableTy.lookup at hvf
    cases hfd : b.ty.fields.find? (·.name == v) with
    | none => rw [hfd] at hvf; cases hvf
    | some vf' => rw [hfd] at hvf; injection hvf with e; subst e; simpa using List.find?_some hfd
  have unique := typed.1
  simp only [TableTy.names,retain,List.map_map,List.map_append,Function.comp_def] at unique
  refine ⟨fun d s r u => ∃ k, keys[r.2]? = some k ∧
    ∃ x ∈ b.rows.zipIdx.filter (fun x => project b.ty.names keep x.1 == k), Sj d s x u,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    have sps := retain_samePlanStreams ((b.ty.fields.filter fun f => f.name != n && f.name != v).map Field.name) f1.grain
    obtain ⟨k,hk,hidx,_⟩ := indexed_origin (xs := keys) (by simp [keys,keep,b]) hr
    have hidx' : (firstPer id ((prior j).rows.map (project (prior j).ty.names ((prior j).ty.names.filter (fun x => x != n && x != v)))))[r.2]? = some k := hidx
    rcases List.mem_append.mp hf1 with h1|h1
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h1
      have absent : g.name ∉ cols := fun hm =>
        (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem hg) _ (List.mem_map.mpr ⟨g.name,hm,rfl⟩) rfl
      simp only [planDeps,widerDeps,atRow,hidx',Option.map_some,Option.getD_some,
        show cols.contains g.name = false by simp [absent],Bool.false_eq_true,↓reduceIte] at hu
      obtain ⟨x,hx,hdep⟩ := List.mem_flatMap.mp hu
      obtain ⟨o,ho,ep,hs⟩ := spec.1 g (List.mem_filter.mp hg).1 nonadd x (List.mem_filter.mp hx).1 u hdep
      obtain ⟨o',ho',ep',es'⟩ := sps.1 o ho
      exact ⟨o',ho',ep'.trans ep,k,hidx,x,hx,by rwa [ep',es']⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h1
      simp only [planDeps,widerDeps,atRow,hidx',Option.map_some,Option.getD_some,
        List.contains_iff_mem.mpr hc,↓reduceIte] at hu
      obtain ⟨x,hx,hdep⟩ := List.mem_flatMap.mp hu
      have hxf := (List.mem_filter.mp hx).1
      obtain ⟨o,ho,ep,hs⟩ := spec.1 vf vmem nonadd x (List.mem_filter.mp hxf).1 u (vname.symm ▸ hdep)
      obtain ⟨o',ho',ep',es'⟩ := sps.1 o ho
      exact ⟨o',ho',ep'.trans ep,k,hidx,x,hxf,by rwa [ep',es']⟩
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 ⟨k1,hk1,x1,hx1,hs1⟩ ⟨k2,hk2,x2,hx2,hs2⟩
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    have sps := retain_samePlanStreams ((b.ty.fields.filter fun f => f.name != n && f.name != v).map Field.name) f1.grain
    obtain ⟨o1,ho1,ep1,es1⟩ := sps.2 o ho
    have coh1 := coherentOrigins_of_samePlanStreams sps coh
    have hk1' : (firstPer id ((prior j).rows.map (project (prior j).ty.names ((prior j).ty.names.filter (fun x => x != n && x != v)))))[r1.2]? = some k1 := hk1
    have eqx : x1 = x2 := by
      rcases List.mem_append.mp hf1 with h1|h1
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h1
        have absent : g.name ∉ cols := fun hm =>
          (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem hg) _ (List.mem_map.mpr ⟨g.name,hm,rfl⟩) rfl
        simp only [planDeps,widerDeps,atRow,hk1',Option.map_some,Option.getD_some,
          show cols.contains g.name = false by simp [absent],Bool.false_eq_true,↓reduceIte] at hu1
        obtain ⟨x0,hx0,hdep0⟩ := List.mem_flatMap.mp hu1
        have gnon : g.grain.risk ≠ .nonAdditive := by rw [cur]; decide
        obtain ⟨og,hog,epg,hsg⟩ := spec.1 g (List.mem_filter.mp hg).1 gnon x0 (List.mem_filter.mp hx0).1 u hdep0
        have esg : og.stream = o1.stream :=
          coherentOrigins_iff.mp coh1 og hog o1 ho1 (epg.trans (equ.trans ep1.symm))
        have eq01 := spec.2.1 g (List.mem_filter.mp hg).1 cur coh1 og hog
          x0 (List.mem_filter.mp hx0).1 x1 (List.mem_filter.mp hx1).1 u epg.symm hdep0
          hsg (by rw [epg,equ,esg,es1]; exact hs1)
        have eq02 := spec.2.1 g (List.mem_filter.mp hg).1 cur coh1 og hog
          x0 (List.mem_filter.mp hx0).1 x2 (List.mem_filter.mp hx2).1 u epg.symm hdep0
          hsg (by rw [epg,equ,esg,es1]; exact hs2)
        exact eq01.symm.trans eq02
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h1
        simp only [planDeps,widerDeps,atRow,hk1',Option.map_some,Option.getD_some,
          List.contains_iff_mem.mpr hc,↓reduceIte] at hu1
        obtain ⟨x0,hx0,hdep0⟩ := List.mem_flatMap.mp hu1
        have hxf0 := (List.mem_filter.mp hx0).1
        have vnon : vf.grain.risk ≠ .nonAdditive := by rw [cur]; decide
        obtain ⟨og,hog,epg,hsg⟩ := spec.1 vf vmem vnon x0 (List.mem_filter.mp hxf0).1 u (vname.symm ▸ hdep0)
        have esg : og.stream = o1.stream :=
          coherentOrigins_iff.mp coh1 og hog o1 ho1 (epg.trans (equ.trans ep1.symm))
        have eq01 := spec.2.1 vf vmem cur coh1 og hog
          x0 (List.mem_filter.mp hxf0).1 x1 (List.mem_filter.mp hx1).1 u epg.symm (vname.symm ▸ hdep0)
          hsg (by rw [epg,equ,esg,es1]; exact hs1)
        have eq02 := spec.2.1 vf vmem cur coh1 og hog
          x0 (List.mem_filter.mp hxf0).1 x2 (List.mem_filter.mp hx2).1 u epg.symm (vname.symm ▸ hdep0)
          hsg (by rw [epg,equ,esg,es1]; exact hs2)
        exact eq01.symm.trans eq02
    subst eqx
    have ek1 : project b.ty.names keep x1.1 = k1 := beq_iff_eq.mp (List.mem_filter.mp hx1).2
    have ek2 : project b.ty.names keep x1.1 = k2 := beq_iff_eq.mp (List.mem_filter.mp hx2).2
    have eqk : k1 = k2 := ek1.symm.trans ek2
    subst eqk
    exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj keysNd hk1 hk2)
  · intro f _ _ _ d fuel key origKey path _ _ _ _ _ _ _
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨_,_,_,hrec,_⟩
      · cases hop
      · cases hop
      · simp [recoveryParent] at hrec
  · intro d s r u _ ⟨_,_,x,hx,hs⟩
    have bnd := (spec.2.2.2 d s x u (List.mem_filter.mp hx).1 hs).1
    exact ⟨by omega,fun eq => by omega⟩

theorem summary_stream (j ns aggs) : preservesStream (.summarize j ns aggs) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  unfold summaryType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨keys,hlookup,check⟩ := ok_bind check
  obtain ⟨_,hallowed,check⟩ := ok_bind check
  cases check
  simp [require] at hallowed
  simp only [evalPlan,hplan,lookup,← ty] at run
  change summarize (prior j).ty ns aggs (prior j).rows = .ok ys at run
  unfold summarize at run
  obtain ⟨_,_,run⟩ := ok_bind run
  obtain ⟨Sj,spec⟩ := valid.stream
  have lt := prior_lt h
  let b := prior j
  let parts := indexedPartitions b.ty.names ns b.rows
  have size : ys.length = parts.length := by simpa [partitions,parts,indexedPartitions] using mapped_size run
  have partsNd : (parts.map Prod.fst).Nodup := by
    simpa [parts,indexedPartitions,List.map_map,Function.comp_def] using
      group_keys_unique b.ty.names ns b.rows
  have unique := typed.1
  simp only [TableTy.names,retain,List.map_map,List.map_append,Function.comp_def] at unique
  change (keys.map Field.name ++ aggs.map Prod.fst).Nodup at unique
  obtain ⟨_,distinct,separate⟩ := List.nodup_append.mp unique
  refine ⟨fun d s r u => ∃ g, parts[r.2]? = some g ∧
    ∃ x ∈ g.2, (d = j ∧ s = 0 ∧ u = ⟨j,x.2⟩) ∨ Sj d s x u,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
    have sps := retain_samePlanStreams ns f1.grain
    obtain ⟨g,hg,hidx,_⟩ := indexed_origin (xs := parts) size hr
    have hidx' : (indexedPartitions (prior j).ty.names ns (prior j).rows)[r.2]? = some g := hidx
    have gmem : ∀ x ∈ g.2, x ∈ b.rows.zipIdx := by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
      intro x hx; exact (List.mem_filter.mp hx).1
    rcases List.mem_append.mp hf1 with h1|h1
    · obtain ⟨kf,hkf,rfl⟩ := List.mem_map.mp h1
      have found := (lookup_all _ _ _ hlookup).2 kf hkf
      have kmem : kf ∈ b.ty.fields := by
        unfold TableTy.lookup at found
        cases hfd : b.ty.fields.find? (·.name == kf.name) with
        | none => rw [hfd] at found; cases found
        | some kf' => rw [hfd] at found; injection found with e; subst e; exact List.mem_of_find?_eq_some hfd
      have absent : kf.name ∉ aggs.map Prod.fst := fun hm =>
        separate _ (List.mem_map_of_mem hkf) _ hm rfl
      simp only [planDeps,groupDeps,atRow,hidx',Option.map_some,Option.getD_some,no_named absent] at hu
      obtain ⟨x,hx,hdep⟩ := List.mem_flatMap.mp hu
      obtain ⟨o,ho,ep,hs⟩ := spec.1 kf kmem nonadd x (gmem x hx) u hdep
      obtain ⟨o',ho',ep',es'⟩ := sps.1 o ho
      exact ⟨o',ho',ep'.trans ep,g,hidx,x,hx,.inr (by rwa [ep',es'])⟩
    · obtain ⟨⟨nm,a⟩,ha,rfl⟩ := List.mem_map.mp h1
      have hcur : a = .count ∨ (∃ e, a = .sum e) ∨ (∃ e, a = .countIf e) := by
        cases a <;> simp [summaryField] at nonadd ⊢
      have hok := hallowed nm a ha
      have hchk : a.checkedType b.ty = .ok a.output := by
        unfold Agg.checkedType at hok ⊢
        split at hok <;> try contradiction
        rename_i h'; rw [ite_eq_left h']
      have hsens : a.sensitive = true := by rcases hcur with rfl|⟨e,rfl⟩|⟨e,rfl⟩ <;> rfl
      have hmeas := checked_measure hchk hsens
      simp only [planDeps,groupDeps,summaryField,atRow,hidx',Option.map_some,Option.getD_some,
        named_lookup distinct ha,groupLineage] at hu
      obtain ⟨x,hx,hcon⟩ := List.mem_flatMap.mp hu
      unfold contributes at hcon
      split at hcon <;> try contradiction
      cases harg : a.measureArg with
      | none =>
        simp only [materialized,harg,baseOccurrence,List.mem_singleton] at hcon
        subst hcon
        obtain ⟨o',ho',ep',es'⟩ := sps.1 ⟨j,0,[]⟩ (by simp [summaryField,measureOrigins,harg,tableOrigins_mem_self])
        exact ⟨o',ho',ep',g,hidx,x,hx,.inl ⟨ep',es',rfl⟩⟩
      | some e =>
        obtain ⟨ev,ecur⟩ := hmeas e harg
        cases hempty : e.grain.origins.isEmpty with
        | true =>
          simp only [materialized,harg,hempty,↓reduceIte,baseOccurrence,List.mem_singleton] at hcon
          subst hcon
          obtain ⟨o',ho',ep',es'⟩ := sps.1 ⟨j,0,[]⟩ (by simp [summaryField,measureOrigins,harg,hempty,tableOrigins_mem_self])
          exact ⟨o',ho',ep',g,hidx,x,hx,.inl ⟨ep',es',rfl⟩⟩
        | false =>
          simp only [materialized,harg,hempty,Bool.false_eq_true,↓reduceIte] at hcon
          have enon : e.grain.risk ≠ .nonAdditive := by rw [ecur]; decide
          obtain ⟨m,gf,hfd,gnon,_,gsub,hdep⟩ := expression_leaf e ev enon hcon
          have gn : gf.name = m := by simpa using List.find?_some hfd
          obtain ⟨o,ho,ep,hs⟩ := spec.1 gf (List.mem_of_find?_eq_some hfd) gnon x (gmem x hx) u (gn.symm ▸ hdep)
          have hom : o ∈ measureOrigins b.ty (readAncestors p i j) j a.measureArg := by simp [measureOrigins,harg,hempty]; exact gsub o ho
          obtain ⟨o',ho',ep',es'⟩ := sps.1 o hom
          exact ⟨o',ho',ep'.trans ep,g,hidx,x,hx,.inr (by rwa [ep',es'])⟩
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 ⟨g1,hg1,x1,hx1,hs1⟩ ⟨g2,hg2,x2,hx2,hs2⟩
    have gmem : ∀ g ∈ parts, ∀ x ∈ g.2, x ∈ b.rows.zipIdx ∧ project b.ty.names ns x.1 = g.1 := by
      intro g hg x hx
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
      have hf' := List.mem_filter.mp hx
      exact ⟨hf'.1,beq_iff_eq.mp hf'.2⟩
    have x1m := (gmem g1 (List.mem_of_getElem? hg1) x1 hx1).1
    have x2m := (gmem g2 (List.mem_of_getElem? hg2) x2 hx2).1
    have hg1' : (indexedPartitions (prior j).ty.names ns (prior j).rows)[r1.2]? = some g1 := hg1
    have eqx : x1 = x2 := by
      by_cases hdj : o.plan = j
      · have u1 : u = ⟨j,x1.2⟩ := by
          rcases hs1 with h1|h1
          · exact h1.2.2
          · exact ((spec.2.2.2 _ _ _ _ x1m h1).2 hdj).2
        have u2 : u = ⟨j,x2.2⟩ := by
          rcases hs2 with h2|h2
          · exact h2.2.2
          · exact ((spec.2.2.2 _ _ _ _ x2m h2).2 hdj).2
        exact zipIdx_eq_of_snd x1m x2m (congrArg Occurrence.index (u1.symm.trans u2))
      · have h1 : Sj o.plan o.stream x1 u := by
          rcases hs1 with h1|h1
          · exact False.elim (hdj h1.1)
          · exact h1
        have h2 : Sj o.plan o.stream x2 u := by
          rcases hs2 with h2|h2
          · exact False.elim (hdj h2.1)
          · exact h2
        obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
        have sps := retain_samePlanStreams ns f1.grain
        obtain ⟨o1,ho1,ep1,es1⟩ := sps.2 o ho
        have coh1 := coherentOrigins_of_samePlanStreams sps coh
        rcases List.mem_append.mp hf1 with ha|ha
        · obtain ⟨kf,hkf,rfl⟩ := List.mem_map.mp ha
          have found := (lookup_all _ _ _ hlookup).2 kf hkf
          have kmem : kf ∈ b.ty.fields := by
            unfold TableTy.lookup at found
            cases hfd : b.ty.fields.find? (·.name == kf.name) with
            | none => rw [hfd] at found; cases found
            | some kf' => rw [hfd] at found; injection found with e; subst e; exact List.mem_of_find?_eq_some hfd
          have absent : kf.name ∉ aggs.map Prod.fst := fun hm =>
            separate _ (List.mem_map_of_mem hkf) _ hm rfl
          simp only [planDeps,groupDeps,atRow,hg1',Option.map_some,Option.getD_some,no_named absent] at hu1
          obtain ⟨x0,hx0,hdep0⟩ := List.mem_flatMap.mp hu1
          have x0m := (gmem g1 (List.mem_of_getElem? hg1) x0 hx0).1
          have knon : kf.grain.risk ≠ .nonAdditive := by rw [cur]; decide
          obtain ⟨okf,hokf,epk,hsk⟩ := spec.1 kf kmem knon x0 x0m u hdep0
          have esk : okf.stream = o1.stream :=
            coherentOrigins_iff.mp coh1 okf hokf o1 ho1 (epk.trans (equ.trans ep1.symm))
          have eq01 := spec.2.1 kf kmem cur coh1 okf hokf x0 x0m x1 x1m u epk.symm hdep0
            hsk (by rw [epk,equ,esk,es1]; exact h1)
          have eq02 := spec.2.1 kf kmem cur coh1 okf hokf x0 x0m x2 x2m u epk.symm hdep0
            hsk (by rw [epk,equ,esk,es1]; exact h2)
          exact eq01.symm.trans eq02
        · obtain ⟨⟨nm,a⟩,hm,rfl⟩ := List.mem_map.mp ha
          have hcur : a = .count ∨ (∃ e, a = .sum e) ∨ (∃ e, a = .countIf e) := by
            cases a <;> simp [summaryField] at cur ⊢
          have hok := hallowed nm a hm
          have hchk : a.checkedType b.ty = .ok a.output := by
            unfold Agg.checkedType at hok ⊢
            split at hok <;> try contradiction
            rename_i h'; rw [ite_eq_left h']
          have hsens : a.sensitive = true := by rcases hcur with rfl|⟨e,rfl⟩|⟨e,rfl⟩ <;> rfl
          have hmeas := checked_measure hchk hsens
          simp only [planDeps,groupDeps,summaryField,atRow,hg1',Option.map_some,Option.getD_some,
            named_lookup distinct hm,groupLineage] at hu1
          obtain ⟨x0,hx0,hcon⟩ := List.mem_flatMap.mp hu1
          have x0m := (gmem g1 (List.mem_of_getElem? hg1) x0 hx0).1
          unfold contributes at hcon
          split at hcon <;> try contradiction
          cases harg : a.measureArg with
          | none =>
            simp only [materialized,harg,baseOccurrence,List.mem_singleton] at hcon
            subst hcon
            exact False.elim (hdj equ.symm)
          | some e =>
            obtain ⟨ev,ecur⟩ := hmeas e harg
            cases hempty : e.grain.origins.isEmpty with
            | true =>
              simp only [materialized,harg,hempty,↓reduceIte,baseOccurrence,List.mem_singleton] at hcon
              subst hcon
              exact False.elim (hdj equ.symm)
            | false =>
              simp only [materialized,harg,hempty,Bool.false_eq_true,↓reduceIte] at hcon
              simp only [summaryField,measureOrigins,harg,Option.map_some,Option.getD_some,hempty,Bool.false_eq_true,↓reduceIte] at ho1 coh1
              have enon : e.grain.risk ≠ .nonAdditive := by rw [ecur]; decide
              obtain ⟨m,gf,hfd,gnon,gcur,gsub,hdep⟩ := expression_leaf e ev enon hcon
              have gn : gf.name = m := by simpa using List.find?_some hfd
              obtain ⟨og,hog,epg,hsg⟩ := spec.1 gf (List.mem_of_find?_eq_some hfd) gnon x0 x0m u (gn.symm ▸ hdep)
              have esg : og.stream = o1.stream :=
                coherentOrigins_iff.mp coh1 og (gsub og hog) o1 ho1 (epg.trans (equ.trans ep1.symm))
              have cohg := coherentOrigins_subset gsub coh1
              have eq01 := spec.2.1 gf (List.mem_of_find?_eq_some hfd) (gcur ecur) cohg og hog x0 x0m x1 x1m u
                epg.symm (gn.symm ▸ hdep) hsg (by rw [epg,equ,esg,es1]; exact h1)
              have eq02 := spec.2.1 gf (List.mem_of_find?_eq_some hfd) (gcur ecur) cohg og hog x0 x0m x2 x2m u
                epg.symm (gn.symm ▸ hdep) hsg (by rw [epg,equ,esg,es1]; exact h2)
              exact eq01.symm.trans eq02
    subst eqx
    have ek1 := (gmem g1 (List.mem_of_getElem? hg1) x1 hx1).2
    have ek2 := (gmem g2 (List.mem_of_getElem? hg2) x1 hx2).2
    have eqk : g1.1 = g2.1 := ek1.symm.trans ek2
    have hm1 : (parts.map Prod.fst)[r1.2]? = some g1.1 := by rw [List.getElem?_map,hg1]; rfl
    have hm2 : (parts.map Prod.fst)[r2.2]? = some g1.1 := by rw [List.getElem?_map,hg2,eqk]; rfl
    exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj partsNd hm1 hm2)
  · intro f _ _ _ d fuel key origKey path _ _ _ _ _ _ _
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨_,_,_,hrec,_⟩
      · cases hop
      · cases hop
      · simp [recoveryParent] at hrec
  · intro d s r u _ ⟨g,hg,x,hx,hs⟩
    have xm : x ∈ b.rows.zipIdx := by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
      exact (List.mem_filter.mp hx).1
    rcases hs with h1|h1
    · exact ⟨by omega,fun eq => by omega⟩
    · have bnd := (spec.2.2.2 d s x u xm h1).1
      exact ⟨by omega,fun eq => by omega⟩

end DanaCore
