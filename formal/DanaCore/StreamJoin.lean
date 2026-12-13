import DanaCore.StreamUnion

namespace DanaCore

theorem leftJoinField_name (b : TableTy) (shift : Nat) (ns : List String) (l r : Bool) (f : Field) :
    (leftJoinField b shift ns l r f).name = f.name := by
  unfold leftJoinField
  cases ns.contains f.name <;> simp only [Bool.false_eq_true,↓reduceIte]
  cases b.lookup f.name <;> rfl

theorem leftJoinField_nonadd {b : TableTy} {shift : Nat} {ns : List String} {l r : Bool} {f : Field}
    (h : (leftJoinField b shift ns l r f).grain.risk ≠ .nonAdditive) : f.grain.risk ≠ .nonAdditive := by
  unfold leftJoinField at h
  cases hc : ns.contains f.name <;> simp only [hc,Bool.false_eq_true,↓reduceIte] at h
  · cases r <;> simp only [Bool.false_eq_true,↓reduceIte] at h
    · intro bad; exact h (by simp [ColGrain.fan,bad,worst])
    · exact h
  · cases hl : b.lookup f.name with
    | error _ => rw [hl] at h; exact h
    | ok other =>
      rw [hl] at h
      have hm : ((if r = true then f.grain else f.grain.fan).merge (shiftOrigins shift other.grain)).risk ≠ .nonAdditive := by
        cases l <;> simp only [Bool.false_eq_true,↓reduceIte] at h
        · intro bad; exact h (by change worst _ .fannedOut = _; rw [bad]; rfl)
        · exact h
      have h1 := (nonadd_worst hm).1
      cases r <;> simp only [Bool.false_eq_true,↓reduceIte] at h1
      · intro bad; exact h1 (by simp [ColGrain.fan,bad,worst])
      · exact h1

theorem leftJoinField_origins_left {b : TableTy} {shift : Nat} {ns : List String} {l r : Bool} {f : Field}
    {o : Origin} (ho : o ∈ f.grain.origins) : o ∈ (leftJoinField b shift ns l r f).grain.origins := by
  unfold leftJoinField
  have hg : o ∈ (if r = true then f.grain else f.grain.fan).origins := by cases r <;> exact ho
  cases ns.contains f.name <;> simp only [Bool.false_eq_true,↓reduceIte]
  · exact hg
  · cases hl : b.lookup f.name with
    | error _ => exact ho
    | ok other =>
      have hm : o ∈ ((if r = true then f.grain else f.grain.fan).merge (shiftOrigins shift other.grain)).origins :=
        mem_orderedOrigins.mpr (List.mem_append_left _ hg)
      cases l <;> exact hm

theorem leftJoinField_origins_cases {b : TableTy} {shift : Nat} {ns : List String} {l r : Bool} {f : Field}
    {o : Origin} (ho : o ∈ (leftJoinField b shift ns l r f).grain.origins) :
    o ∈ f.grain.origins ∨ ∃ fy, ns.contains f.name = true ∧ b.lookup f.name = .ok fy ∧
      o ∈ (shiftOrigins shift fy.grain).origins := by
  unfold leftJoinField at ho
  cases hc : ns.contains f.name <;> simp only [hc,Bool.false_eq_true,↓reduceIte] at ho
  · exact .inl (by cases r <;> exact ho)
  · cases hl : b.lookup f.name with
    | error _ => rw [hl] at ho; exact .inl ho
    | ok fy =>
      rw [hl] at ho
      have hm : o ∈ orderedOrigins ((if r = true then f.grain else f.grain.fan).origins ++
          (shiftOrigins shift fy.grain).origins) := by cases l <;> exact ho
      rcases List.mem_append.mp (mem_orderedOrigins.mp hm) with h1|h2
      · exact .inl (by cases r <;> exact h1)
      · exact .inr ⟨fy,rfl,rfl,h2⟩

theorem leftJoinField_right_active {b : TableTy} {shift : Nat} {ns : List String} {l r : Bool} {f fy : Field}
    (hns : ns.contains f.name = true) (hlu : b.lookup f.name = .ok fy)
    (cur : (leftJoinField b shift ns l r f).grain.risk = .current) :
    l = true ∧ fy.grain.risk = .current ∧
      ∀ o ∈ (shiftOrigins shift fy.grain).origins, o ∈ (leftJoinField b shift ns l r f).grain.origins := by
  unfold leftJoinField at cur ⊢
  simp only [hns,↓reduceIte,hlu] at cur ⊢
  cases l
  · simp only [Bool.false_eq_true,↓reduceIte] at cur
    exact False.elim (fan_inactive _ cur)
  · simp only [↓reduceIte] at cur ⊢
    exact ⟨trivial,(current_worst cur).2,fun o ho => mem_orderedOrigins.mpr (List.mem_append_right _ ho)⟩

theorem join_stream (kind a b ns) : preservesStream (.join kind a b ns) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,ha,check⟩ := ok_bind check
  obtain ⟨_,hb,check⟩ := ok_bind check
  obtain ⟨pa,hpa,rfl,ta,xa,va⟩ := parents a _ ha
  obtain ⟨pb,hpb,rfl,tb,xb,vb⟩ := parents b _ hb
  simp only [evalPlan,hpa,hpb,xa,xb,← ta,← tb] at run; cases run
  rw [← ta,← tb] at check
  unfold joinType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,la,check⟩ := ok_bind check
  obtain ⟨_,lb,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  obtain ⟨Sa,specA⟩ := va.stream
  obtain ⟨Sb,specB⟩ := vb.stream
  have lta := prior_lt ha
  have ltb := prior_lt hb
  let shift := nextStream (prior a).ty
  let ms := matchRows kind (prior a).ty (prior b).ty ns (prior a).rows (prior b).rows
  have erase := match_erase kind (prior a).ty (prior b).ty ns (prior a).rows (prior b).rows
  have size : ((prior a).rows.flatMap (joinRow kind (prior a).ty (prior b).ty ns (prior b).rows)).length = ms.length := by
    rw [← erase,List.length_map]
  generalize hd : Label.join _ _ = dlab at typed ⊢
  let rawFs := joinFields kind (prior a).ty (prior b).ty ns dlab
  let streams := distinctStreams rawFs
  let Spre : Nat → Nat → IndexedRow → Occurrence → Prop := fun d s r u =>
    ∃ pair, ms[r.2]? = some pair ∧
      ((s < shift ∧ Sa d s pair.1 u) ∨
       (shift ≤ s ∧ ∃ y, pair.2 = some y ∧ Sb d (s - shift) y u))
  refine ⟨fun d s' r u => ∃ s ∈ streams, streams.idxOf s = s' ∧ Spre d s r u,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨rf,hrf,rfl⟩ := List.mem_map.mp hf
    dsimp only [canonicalizeField] at nonadd
    obtain ⟨pair,hpm,hidx,_⟩ := indexed_origin (xs := ms) size hr
    have hidx' : (matchRows kind (prior a).ty (prior b).ty ns (prior a).rows (prior b).rows)[r.2]? = some pair := hidx
    have hrf' : rf ∈ joinFields kind (prior a).ty (prior b).ty ns dlab := hrf
    unfold joinFields at hrf'
    split at hrf'
    · have memA : rf.name ∈ (prior a).ty.names := List.mem_map_of_mem hrf'
      simp only [canonicalizeField,planDeps,joinDeps,atRow,hidx',Option.map_some,Option.getD_some,
        List.contains_iff_mem.mpr memA,↓reduceIte,fromLeft] at hu
      obtain ⟨ox,hox,ep,hs⟩ := specA.1 rf hrf' nonadd pair.1 (match_members hpm).1 u hu
      have osmem : ox.stream ∈ streams := distinctStreams_mem hrf hox
      exact ⟨{ox with stream := streams.idxOf ox.stream},mem_canonicalizeField_origins.mpr ⟨ox,hox,rfl⟩,
        ep,ox.stream,osmem,rfl,pair,hidx,.inl ⟨nextStream_gt hrf' hox,hs⟩⟩
    · rename_i ordinary
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ordinary
      rcases List.mem_append.mp hrf' with hl|hr'
      · obtain ⟨fx,hfx,rfl⟩ := List.mem_map.mp hl
        have nm := leftJoinField_name (prior b).ty (nextStream (prior a).ty) ns ((prior a).ty.grain.covers ns) ((prior b).ty.grain.covers ns) fx
        have memA : fx.name ∈ (prior a).ty.names := List.mem_map_of_mem hfx
        simp only [canonicalizeField,nm,planDeps,joinDeps,atRow,hidx',Option.map_some,Option.getD_some,
          List.contains_iff_mem.mpr memA,↓reduceIte,fromLeft] at hu
        have fxnon := leftJoinField_nonadd nonadd
        obtain ⟨ox,hox,ep,hs⟩ := specA.1 fx hfx fxnon pair.1 (match_members hpm).1 u hu
        have oxin := leftJoinField_origins_left (b := (prior b).ty) (shift := shift) (ns := ns)
          (l := (prior a).ty.grain.covers ns) (r := (prior b).ty.grain.covers ns) hox
        have osmem : ox.stream ∈ streams := distinctStreams_mem hrf oxin
        exact ⟨{ox with stream := streams.idxOf ox.stream},mem_canonicalizeField_origins.mpr ⟨ox,oxin,rfl⟩,
          ep,ox.stream,osmem,rfl,pair,hidx,.inl ⟨nextStream_gt hfx hox,hs⟩⟩
      · obtain ⟨fy,hfy,rfl⟩ := List.mem_map.mp hr'
        have fresh : fy.name ∉ (prior a).ty.names := by
          have nd := typed.1
          simp only [TableTy.names,canonicalizeFields_names,join_names ordinary] at nd
          have mem : fy.name ∈ extraNames (prior b).ty ns := by
            simpa [extraNames,TableTy.names,List.filter_map,Function.comp_def] using
              (List.mem_map_of_mem (f := Field.name) hfy)
          exact fun hm => (List.nodup_append.mp nd).2.2 _ hm _ mem rfl
        have hnotA : (prior a).ty.names.contains fy.name = false := by simp [fresh]
        simp only [canonicalizeField,rightJoinField,planDeps,joinDeps,atRow,hidx',Option.map_some,
          Option.getD_some,hnotA,Bool.false_eq_true,↓reduceIte,fromRight] at hu
        cases hp2 : pair.2 with
        | none => simp [hp2] at hu
        | some y =>
          simp only [hp2,Option.map_some,Option.getD_some] at hu
          have fynon : fy.grain.risk ≠ .nonAdditive := by
            simp only [rightJoinField] at nonadd
            cases hl : (prior a).ty.grain.covers ns <;> simp only [hl,Bool.false_eq_true,↓reduceIte] at nonadd
            · intro bad; exact nonadd (by unfold ColGrain.fan shiftOrigins; dsimp only; rw [bad]; rfl)
            · exact nonadd
          obtain ⟨oy,hoy,ep,hs⟩ := specB.1 fy (List.mem_filter.mp hfy).1 fynon y ((match_members hpm).2 y hp2).1 u hu
          let o1 : Origin := {oy with stream := oy.stream + shift}
          have o1in : o1 ∈ (rightJoinField shift kind.outer ((prior a).ty.grain.covers ns) dlab fy).grain.origins := by
            simp only [rightJoinField]; cases (prior a).ty.grain.covers ns <;> exact mem_shiftOrigins.mpr ⟨oy,hoy,rfl⟩
          have osmem : o1.stream ∈ streams := distinctStreams_mem hrf o1in
          exact ⟨{o1 with stream := streams.idxOf o1.stream},mem_canonicalizeField_origins.mpr ⟨o1,o1in,rfl⟩,
            ep,o1.stream,osmem,rfl,pair,hidx,.inr ⟨Nat.le_add_left shift oy.stream,y,hp2,by simpa [o1] using hs⟩⟩
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 ⟨s1,hs1m,e1,pair1,hp1,hpre1⟩ ⟨s2,hs2m,e2,pair2,hp2,hpre2⟩
    obtain ⟨rf,hrf,rfl⟩ := List.mem_map.mp hf
    dsimp only [canonicalizeField] at cur hu1
    have cohrf : coherentOrigins rf.grain.origins = true := by
      rwa [coherentOrigins_canonicalize (fun o' ho' => distinctStreams_mem hrf ho')] at coh
    obtain ⟨o1,ho1,rfl⟩ := mem_canonicalizeField_origins.mp ho
    have s1eq : s1 = o1.stream := idxOf_inj hs1m (distinctStreams_mem hrf ho1) e1
    have s2eq : s2 = o1.stream := idxOf_inj hs2m (distinctStreams_mem hrf ho1) e2
    subst s1eq s2eq
    have hrf' : rf ∈ joinFields kind (prior a).ty (prior b).ty ns dlab := hrf
    have hp1' : (matchRows kind (prior a).ty (prior b).ty ns (prior a).rows (prior b).rows)[r1.2]? = some pair1 := hp1
    unfold joinFields at hrf'
    split at hrf'
    · rename_i existence
      have slt : o1.stream < shift := nextStream_gt hrf' ho1
      have hmem : rf.name ∈ (prior a).ty.names := List.mem_map_of_mem hrf'
      simp only [planDeps,joinDeps,List.contains_iff_mem.mpr hmem,↓reduceIte,atRow,hp1',
        Option.map_some,Option.getD_some,fromLeft] at hu1
      rcases hpre1 with ⟨_,hsa1⟩|⟨hge,_⟩
      · rcases hpre2 with ⟨_,hsa2⟩|⟨hge,_⟩
        · have eqx := specA.2.1 rf hrf' cur cohrf o1 ho1 pair1.1 (match_members (List.mem_of_getElem? hp1)).1
            pair2.1 (match_members (List.mem_of_getElem? hp2)).1 u equ hu1 hsa1 hsa2
          have safe : kind = .semi ∨ kind = .anti ∨ (prior b).ty.grain.covers ns := by
            simp only [Bool.or_eq_true,beq_iff_eq] at existence
            exact existence.imp_right Or.inl
          obtain ⟨x1,p1⟩ := pair1; obtain ⟨x2,p2⟩ := pair2; dsimp only at eqx; subst eqx
          exact zipIdx_eq_of_snd hr1 hr2 (matchRows_left_inj vb.keys safe hp1 hp2)
        · omega
      · omega
    · rename_i ordinary
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ordinary
      rcases List.mem_append.mp hrf' with hl|hr'
      · obtain ⟨fx,hfx,rfl⟩ := List.mem_map.mp hl
        obtain ⟨rightCov,curA,_⟩ := left_active hfx (label_names lb) vb.keys.1.1 cur
        have hnm : (leftJoinField (prior b).ty (nextStream (prior a).ty) ns ((prior a).ty.grain.covers ns) ((prior b).ty.grain.covers ns) fx).name = fx.name := by
          cases h : ns.contains fx.name <;> cases g : (prior b).ty.lookup fx.name <;>
            simp only [Bool.false_eq_true,ite_false,ite_true,leftJoinField,h,g]
        have hmem : fx.name ∈ (prior a).ty.names := List.mem_map_of_mem hfx
        simp only [planDeps,joinDeps,atRow,hp1',Option.map_some,Option.getD_some,
          hnm,List.contains_iff_mem.mpr hmem,↓reduceIte,fromLeft] at hu1
        rcases leftJoinField_origins_cases ho1 with hox|⟨fy,hns,hlu,hoyS⟩
        · have slt : o1.stream < shift := nextStream_gt hfx hox
          rcases hpre1 with ⟨_,hsa1⟩|⟨hge,_⟩
          · rcases hpre2 with ⟨_,hsa2⟩|⟨hge,_⟩
            · have cohA := coherentOrigins_subset (fun o' ho' => leftJoinField_origins_left ho') cohrf
              have eqx := specA.2.1 fx hfx curA cohA o1 hox pair1.1 (match_members (List.mem_of_getElem? hp1)).1
                pair2.1 (match_members (List.mem_of_getElem? hp2)).1 u equ hu1 hsa1 hsa2
              obtain ⟨x1,p1⟩ := pair1; obtain ⟨x2,p2⟩ := pair2; dsimp only at eqx; subst eqx
              exact zipIdx_eq_of_snd hr1 hr2 (matchRows_left_inj vb.keys (.inr (.inr rightCov)) hp1 hp2)
            · omega
          · omega
        · obtain ⟨oy,_,heqo⟩ := mem_shiftOrigins.mp hoyS
          have sge : shift ≤ o1.stream := by rw [heqo]; exact Nat.le_add_left shift oy.stream
          have nonA : fx.grain.risk ≠ .nonAdditive := by rw [curA]; decide
          obtain ⟨ox,hox,epx,_⟩ := specA.1 fx hfx nonA pair1.1 (match_members (List.mem_of_getElem? hp1)).1 u hu1
          have slt : ox.stream < shift := nextStream_gt hfx hox
          have eqs : ox.stream = o1.stream :=
            coherentOrigins_iff.mp cohrf ox (leftJoinField_origins_left hox) o1 ho1 (epx.trans equ)
          omega
      · obtain ⟨fy,hfy,rfl⟩ := List.mem_map.mp hr'
        have fresh : fy.name ∉ (prior a).ty.names := by
          have nd := typed.1
          simp only [TableTy.names,canonicalizeFields_names,join_names ordinary] at nd
          have mem : fy.name ∈ extraNames (prior b).ty ns := by
            simpa [extraNames,TableTy.names,List.filter_map,Function.comp_def] using
              (List.mem_map_of_mem (f := Field.name) hfy)
          exact fun h => (List.nodup_append.mp nd).2.2 _ h _ mem rfl
        have hrnm : (rightJoinField (nextStream (prior a).ty) kind.outer ((prior a).ty.grain.covers ns) dlab fy).name = fy.name := rfl
        simp only [planDeps,joinDeps,atRow,hp1',Option.map_some,Option.getD_some] at hu1
        rw [hrnm,show (prior a).ty.names.contains fy.name = false by simp [fresh]] at hu1
        simp only [Bool.false_eq_true,↓reduceIte] at hu1
        simp only [rightJoinField] at cur cohrf ho1
        cases hlc : (prior a).ty.grain.covers ns with
        | false => simp only [hlc,Bool.false_eq_true,↓reduceIte] at cur; exact False.elim (fan_inactive _ cur)
        | true =>
          simp only [hlc,↓reduceIte] at cur cohrf ho1
          obtain ⟨oy,hoy,heqo⟩ := mem_shiftOrigins.mp ho1
          have sge : shift ≤ o1.stream := by rw [heqo]; exact Nat.le_add_left shift oy.stream
          rcases hpre1 with ⟨hlt,_⟩|⟨_,y1,hy1,hsb1⟩
          · omega
          · rcases hpre2 with ⟨hlt,_⟩|⟨_,y2,hy2,hsb2⟩
            · omega
            · have cohB : coherentOrigins fy.grain.origins = true := by rwa [coherentOrigins_shift] at cohrf
              have eqp : o1.plan = oy.plan := by rw [heqo]
              have eqs : o1.stream - shift = oy.stream := by rw [heqo]; dsimp only [shift]; omega
              simp only [fromRight,hy1] at hu1
              have eqy := specB.2.1 fy (List.mem_filter.mp hfy).1 cur cohB oy hoy
                y1 ((match_members (List.mem_of_getElem? hp1)).2 y1 hy1).1
                y2 ((match_members (List.mem_of_getElem? hp2)).2 y2 hy2).1 u (equ.trans eqp) hu1
                (by rwa [eqp,eqs] at hsb1) (by rwa [eqp,eqs] at hsb2)
              subst eqy
              obtain ⟨x1,p1⟩ := pair1; obtain ⟨x2,p2⟩ := pair2; dsimp only at hy1 hy2; subst hy1 hy2
              exact zipIdx_eq_of_snd hr1 hr2 (matchRows_right_inj va.keys hlc hp1 hp2)
  · intro f hf nonadd coh d fuel key origKey path o ho r hr u equ ⟨s,hsm,es,pair,hp,hpre⟩
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
      · cases hop
      · cases hop
      · obtain ⟨rf,hrf,rfl⟩ := List.mem_map.mp hf
        dsimp only [canonicalizeField] at nonadd
        have cohrf : coherentOrigins rf.grain.origins = true := by
          rwa [coherentOrigins_canonicalize (fun o' ho' => distinctStreams_mem hrf ho')] at coh
        obtain ⟨o1,ho1,rfl⟩ := mem_canonicalizeField_origins.mp ho
        have seq : s = o1.stream := idxOf_inj hsm (distinctStreams_mem hrf ho1) es
        subst seq
        simp only [canonicalizeField,recoveryParent,hpa,Option.map_some,Option.getD_some,← ta] at hrec
        split at hrec <;> try contradiction
        rename_i notShared
        have hrf' : rf ∈ joinFields kind (prior a).ty (prior b).ty ns dlab := hrf
        have rfRow : ((prior a).rows.flatMap (joinRow kind (prior a).ty (prior b).ty ns (prior b).rows))[r.2]? = some r.1 :=
          (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
        have eqr : r.1 = joined kind (prior b).ty ns pair.1.1 (pair.2.map Prod.fst) := by
          rw [← erase,List.getElem?_map,hp] at rfRow
          exact (Option.some.inj rfRow).symm
        by_cases hleft : (prior a).ty.names.contains rf.name = true
        · rw [ite_eq_left hleft] at hrec; cases hrec
          have keep : key ⊆ (prior a).ty.names := by
            cases fuel <;> try contradiction
            rw [ta]; exact (path_info hpa path').1
          have fxInfo : ∃ fx ∈ (prior a).ty.fields, fx.name = rf.name ∧ fx.grain.risk ≠ .nonAdditive ∧
              fx.grain.origins = rf.grain.origins := by
            unfold joinFields at hrf'
            split at hrf'
            · exact ⟨rf,hrf',rfl,nonadd,rfl⟩
            · rename_i ordinary
              simp only [Bool.or_eq_true,beq_iff_eq,not_or] at ordinary
              rcases List.mem_append.mp hrf' with hl|hr'
              · obtain ⟨fx,hfx,rfl⟩ := List.mem_map.mp hl
                have nm := leftJoinField_name (prior b).ty (nextStream (prior a).ty) ns ((prior a).ty.grain.covers ns) ((prior b).ty.grain.covers ns) fx
                have hnotns : ns.contains fx.name = false := by
                  cases hc : ns.contains fx.name with
                  | false => rfl
                  | true =>
                    have h1 : (kind != .semi) = true := bne_iff_ne.mpr ordinary.1
                    have h2 : (kind != .anti) = true := bne_iff_ne.mpr ordinary.2
                    rw [nm] at notShared
                    exact False.elim (notShared (by simp only [hc,h1,h2,Bool.and_true]))
                refine ⟨fx,hfx,nm.symm,leftJoinField_nonadd nonadd,?_⟩
                unfold leftJoinField
                simp only [hnotns,Bool.false_eq_true,↓reduceIte]
                cases (prior b).ty.grain.covers ns <;> rfl
              · obtain ⟨fy,hfy,rfl⟩ := List.mem_map.mp hr'
                have nd := typed.1
                simp only [TableTy.names,canonicalizeFields_names,join_names ordinary] at nd
                have mem : fy.name ∈ extraNames (prior b).ty ns := by
                  simpa [extraNames,TableTy.names,List.filter_map,Function.comp_def] using
                    (List.mem_map_of_mem (f := Field.name) hfy)
                exact False.elim ((List.nodup_append.mp nd).2.2 _ (List.contains_iff_mem.mp hleft) _ mem rfl)
          obtain ⟨fx,hfx,fxnm,fxnon,fxor⟩ := fxInfo
          have slt : o1.stream < shift := nextStream_gt hfx (fxor.symm ▸ ho1)
          rcases hpre with ⟨_,hsa⟩|⟨hge,_⟩
          · obtain ⟨st,rows,srcRow,hread,hsrc,hpx⟩ := specA.2.2.1 fx hfx fxnon (fxor.symm ▸ cohrf)
              d fuel key origKey (fxnm.symm ▸ path') o1 (fxor.symm ▸ ho1) pair.1
              (match_members (List.mem_of_getElem? hp)).1 u equ hsa
            refine ⟨st,rows,srcRow,hread,hsrc,(project_eq_congr ?_).trans hpx⟩
            intro m hm
            obtain ⟨_,eqj⟩ := joined_prefix kind (prior b).ty ns pair.1.1 (pair.2.map Prod.fst)
            have outNm : ∃ more, (canonicalizeFields rawFs).map Field.name = (prior a).ty.names ++ more := by
              rw [canonicalizeFields_names]
              by_cases ordinary : kind ≠ .semi ∧ kind ≠ .anti
              · exact ⟨_,join_names ordinary⟩
              · by_cases hsemi : kind = .semi
                · subst hsemi; exact ⟨[],by simp [rawFs,joinFields,TableTy.names]⟩
                · have hanti : kind = .anti := by grind
                  subst hanti; exact ⟨[],by simp [rawFs,joinFields,TableTy.names]⟩
            obtain ⟨_,enm⟩ := outNm
            change List.lookup m (((canonicalizeFields rawFs).map Field.name).zip r.1) = _
            rw [enm,eqr,eqj,lookup_prefix (row_width (va.keys.1.2 _ (indexed_mem (match_members (List.mem_of_getElem? hp)).1))) (keep hm)]
          · omega
        · rw [ite_eq_right hleft] at hrec; cases hrec
          have keep : key ⊆ (prior b).ty.names := by
            cases fuel <;> try contradiction
            rw [tb]; exact (path_info hpb path').1
          have ordinary : kind ≠ .semi ∧ kind ≠ .anti := by
            unfold joinFields at hrf'
            split at hrf'
            · exact False.elim (hleft (List.contains_iff_mem.mpr (List.mem_map_of_mem hrf')))
            · rename_i o'; simpa [Bool.or_eq_true,beq_iff_eq,not_or] using o'
          unfold joinFields at hrf'
          simp only [beq_eq_false_iff_ne.mpr ordinary.1,beq_eq_false_iff_ne.mpr ordinary.2,
            Bool.false_or,Bool.false_eq_true,↓reduceIte] at hrf'
          rcases List.mem_append.mp hrf' with hl|hr'
          · obtain ⟨fx,hfx,rfl⟩ := List.mem_map.mp hl
            rw [leftJoinField_name] at hleft
            exact False.elim (hleft (List.contains_iff_mem.mpr (List.mem_map_of_mem hfx)))
          · obtain ⟨fy,hfy,rfl⟩ := List.mem_map.mp hr'
            have fynon : fy.grain.risk ≠ .nonAdditive := by
              simp only [rightJoinField] at nonadd
              cases hl : (prior a).ty.grain.covers ns <;> simp only [hl,Bool.false_eq_true,↓reduceIte] at nonadd
              · intro bad; exact nonadd (by unfold ColGrain.fan shiftOrigins; dsimp only; rw [bad]; rfl)
              · exact nonadd
            have fysh : (rightJoinField shift kind.outer ((prior a).ty.grain.covers ns) dlab fy).grain.origins =
                (shiftOrigins shift fy.grain).origins := by
              simp only [rightJoinField]; cases (prior a).ty.grain.covers ns <;> rfl
            rw [fysh] at cohrf ho1
            obtain ⟨oy,hoy,heqo⟩ := mem_shiftOrigins.mp ho1
            have sge : shift ≤ o1.stream := by rw [heqo]; exact Nat.le_add_left shift oy.stream
            rcases hpre with ⟨hlt,_⟩|⟨_,y,hy,hsb⟩
            · omega
            · have cohB : coherentOrigins fy.grain.origins = true := by rwa [coherentOrigins_shift] at cohrf
              have eqs : o1.stream - shift = oy.stream := by rw [heqo]; dsimp only [shift]; omega
              obtain ⟨st,rows,srcRow,hread,hsrc,hpy⟩ := specB.2.2.1 fy (List.mem_filter.mp hfy).1 fynon cohB
                d fuel key origKey path' oy hoy y ((match_members (List.mem_of_getElem? hp)).2 y hy).1 u equ
                (by rwa [eqs] at hsb)
              have unique := typed.1
              simp only [TableTy.names,canonicalizeFields_names,join_names ordinary] at unique
              refine ⟨st,rows,srcRow,hread,hsrc,?_⟩
              change (project ((canonicalizeFields rawFs).map Field.name) key r.1).map Value.payload = _
              rw [canonicalizeFields_names,join_names ordinary,eqr,hy]
              exact (right_key_payloads va.keys.1 vb.keys.1 unique (label_names la) (label_names lb) keep
                (by rw [← hy]; exact List.mem_of_getElem? hp)).trans hpy
  · intro d s' r u _ ⟨s,_,_,pair,hp,hpre⟩
    rcases hpre with ⟨_,hsa⟩|⟨_,y,hy,hsb⟩
    · have bnd := (specA.2.2.2 d s pair.1 u (match_members (List.mem_of_getElem? hp)).1 hsa).1
      exact ⟨by omega,fun eq => by omega⟩
    · have bnd := (specB.2.2.2 d (s - shift) y u ((match_members (List.mem_of_getElem? hp)).2 y hy).1 hsb).1
      exact ⟨by omega,fun eq => by omega⟩

theorem stream_rule (op) (other : ∀ j arm, op ≠ .read j arm) : preservesStream op := by
  cases op
  case read => exact False.elim (other _ _ rfl)
  case «where» => apply where_stream
  case select => apply select_stream
  case drop => apply drop_stream
  case rename => apply rename_stream
  case derive => apply derive_stream
  case sort => apply sort_stream
  case limit => apply limit_stream
  case distinct => apply distinct_stream
  case dedupe => apply dedupe_stream
  case join => apply join_stream
  case union => apply union_stream
  case summarize => apply summary_stream
  case window => apply window_stream
  case wider => apply wider_stream
  case longer => apply longer_stream
  case redact => apply redact_stream
  case pseudonymize => apply pseudo_stream
  case groups => apply groups_stream
  case cells => apply cells_stream
  case shuffle => apply shuffle_stream
  case declassify => apply declassify_stream

end DanaCore
