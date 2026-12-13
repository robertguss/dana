import DanaCore.StreamReshape

namespace DanaCore

theorem mem_mult_ge_one {α : Type} {xs : List α} {f : α → Lineage} {u : Occurrence} {a : α}
    (ha : a ∈ xs) (hu : u ∈ f a) : 1 ≤ multiplicity u f xs := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    unfold multiplicity at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ha with rfl|ht
    · have := List.count_pos_iff.mpr hu; omega
    · have := ih ht; omega

theorem mult_le_one_getElem?_inj {α : Type} {xs : List α} {f : α → Lineage} {u : Occurrence}
    (h : multiplicity u f xs ≤ 1) {k1 k2 : Nat} {a1 a2 : α}
    (h1 : xs[k1]? = some a1) (h2 : xs[k2]? = some a2)
    (u1 : u ∈ f a1) (u2 : u ∈ f a2) : k1 = k2 := by
  induction xs generalizing k1 k2 with
  | nil => simp at h1
  | cons x xs ih =>
    have hsum : (f x).count u + multiplicity u f xs ≤ 1 := by
      simpa only [multiplicity,List.map_cons,List.sum_cons] using h
    cases k1 with
    | zero =>
      cases k2 with
      | zero => rfl
      | succ k2 =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at h1; subst h1
        simp only [List.getElem?_cons_succ] at h2
        have c1 := List.count_pos_iff.mpr u1
        have c2 := mem_mult_ge_one (List.mem_of_getElem? h2) u2
        omega
    | succ k1 =>
      cases k2 with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at h2; subst h2
        simp only [List.getElem?_cons_succ] at h1
        have c1 := mem_mult_ge_one (List.mem_of_getElem? h1) u1
        have c2 := List.count_pos_iff.mpr u2
        omega
      | succ k2 =>
        simp only [List.getElem?_cons_succ] at h1 h2
        exact congrArg Nat.succ (ih (by omega) h1 h2)

theorem nodup_indicator_mult {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (nd : xs.Nodup)
    (x0 : α) (u : Occurrence) :
    multiplicity u (fun x => if x == x0 then [u] else []) xs ≤ 1 := by
  induction xs with
  | nil => simp [multiplicity]
  | cons x xs ih =>
    obtain ⟨notIn,tail⟩ := List.nodup_cons.mp nd
    change (if x == x0 then [u] else []).count u +
      multiplicity u (fun y => if y == x0 then [u] else []) xs ≤ 1
    by_cases eq : x = x0
    · subst eq
      have rest : multiplicity u (fun y => if y == x then [u] else []) xs = 0 := by
        unfold multiplicity
        have z : ∀ y ∈ xs, (if y == x then [u] else []).count u = 0 := by
          intro y hy
          have ne : (y == x) = false := beq_eq_false_iff_ne.mpr (fun e => notIn (e ▸ hy))
          simp [ne]
        rw [List.map_congr_left (g := fun _ => 0) z,sum_const,Nat.mul_zero]
      rw [rest]
      simp
    · have ne : (x == x0) = false := beq_eq_false_iff_ne.mpr eq
      simp only [ne,Bool.false_eq_true,↓reduceIte,List.count_nil,Nat.zero_add]
      exact ih tail

theorem matchRows_left_inj {kind a b ns xs ys} (validB : keyBag b ys)
    (safe : kind = .semi ∨ kind = .anti ∨ b.grain.covers ns)
    {k1 k2 : Nat} {x : IndexedRow} {p1 p2 : Option IndexedRow}
    (h1 : (matchRows kind a b ns xs ys)[k1]? = some (x,p1))
    (h2 : (matchRows kind a b ns xs ys)[k2]? = some (x,p2)) : k1 = k2 := by
  let u0 : Occurrence := ⟨0,0⟩
  let lin : IndexedRow → Lineage := fun r => if r == x then [u0] else []
  have hm := Nat.le_trans (left_inherited u0 lin kind a b ns xs ys validB safe)
    (nodup_indicator_mult (zipIdx_nodup xs) x u0)
  exact mult_le_one_getElem?_inj hm h1 h2 (by simp [fromLeft,lin]) (by simp [fromLeft,lin])

theorem matchRows_right_inj {kind a b ns xs ys} (validA : keyBag a xs)
    (safe : a.grain.covers ns)
    {k1 k2 : Nat} {x1 x2 y : IndexedRow}
    (h1 : (matchRows kind a b ns xs ys)[k1]? = some (x1,some y))
    (h2 : (matchRows kind a b ns xs ys)[k2]? = some (x2,some y)) : k1 = k2 := by
  let u0 : Occurrence := ⟨0,0⟩
  let lin : IndexedRow → Lineage := fun r => if r == y then [u0] else []
  have hm := Nat.le_trans (right_inherited u0 lin kind a b ns xs ys validA (.inr (.inr safe)))
    (nodup_indicator_mult (zipIdx_nodup ys) y u0)
  exact mult_le_one_getElem?_inj hm h1 h2 (by simp [fromRight,lin]) (by simp [fromRight,lin])

theorem certifiedPath_origins_plan {p d fuel i n key origKey q f}
    (plan : p.plans[i]? = some q) (hfd : q.ty.fields.find? (·.name == n) = some f)
    (path : certifiedPath p d fuel i n key = some (d, origKey)) :
    ∀ o ∈ f.grain.origins, o.plan = d := by
  cases fuel with
  | zero => simp [certifiedPath] at path
  | succ fuel =>
    simp only [certifiedPath,plan,hfd] at path
    split at path <;> try contradiction
    rename_i cond
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cond
    exact cond.1.2

theorem dedupe_stream (j ns) : preservesStream (.dedupe j ns) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hplan,lookup,← ty] at run; cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  have lt := prior_lt h
  let b := prior j
  let sel := retainedIndices (project b.ty.names ns) b.rows
  have erase : sel.map Prod.fst = firstPer (project b.ty.names ns) b.rows :=
    retained_rows (project b.ty.names ns) b.rows
  have size : (firstPer (project b.ty.names ns) b.rows).length = sel.length := by
    rw [← erase,List.length_map]
  have sub : sel.Sublist b.rows.zipIdx := first_sublist _ _
  have selNd : sel.Nodup := sub.nodup (zipIdx_nodup b.rows)
  have keyNd : (sel.map fun x => project b.ty.names ns x.1).Nodup :=
    first_keys (fun x : IndexedRow => project b.ty.names ns x.1) b.rows.zipIdx
  have hne : (Op.dedupe j ns != Op.distinct j) = true := rfl
  refine ⟨fun d s r u => ∃ x, sel[r.2]? = some x ∧ Sj d s x u,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hgm : g ∈ b.ty.fields := ty ▸ hg
    simp only [hne,Bool.true_and] at nonadd hu ⊢
    have gnon : g.grain.risk ≠ .nonAdditive := by
      split at nonadd
      · rename_i hr'; have := (Bool.and_eq_true_iff.mp hr').1
        rw [beq_iff_eq.mp this]; decide
      · exact nonadd
    have fnam : (if (g.grain.risk == .fannedOut && recoverable p p.plans.length j g.name ns) = true
        then {g with grain := {g.grain with risk := .current}} else g).name = g.name := by split <;> rfl
    have forig : (if (g.grain.risk == .fannedOut && recoverable p p.plans.length j g.name ns) = true
        then {g with grain := {g.grain with risk := .current}} else g).grain.origins = g.grain.origins := by
      split <;> rfl
    obtain ⟨x,hx,hidx,_⟩ := indexed_origin (xs := sel) size hr
    have hidx' : (retainedIndices (project (prior j).ty.names ns) (prior j).rows)[r.2]? = some x := hidx
    simp only [planDeps,selectedIndices,through,fnam,atRow,hidx',Option.map_some,Option.getD_some] at hu
    obtain ⟨o,ho,ep,hs⟩ := spec.1 g hgm gnon x (sub.subset hx) u hu
    exact ⟨o,forig.symm ▸ ho,ep,x,hidx,hs⟩
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 ⟨x1,hx1,hs1⟩ ⟨x2,hx2,hs2⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hgm : g ∈ b.ty.fields := ty ▸ hg
    simp only [hne,Bool.true_and] at cur coh ho hu1
    have x1m : x1 ∈ b.rows.zipIdx := sub.subset (List.mem_of_getElem? hx1)
    have x2m : x2 ∈ b.rows.zipIdx := sub.subset (List.mem_of_getElem? hx2)
    by_cases hrec : (g.grain.risk == .fannedOut && recoverable p p.plans.length j g.name ns) = true
    · simp only [hrec,↓reduceIte] at coh ho
      obtain ⟨hfan,cert⟩ := Bool.and_eq_true_iff.mp hrec
      have gnon : g.grain.risk ≠ .nonAdditive := by rw [beq_iff_eq.mp hfan]; decide
      unfold recoverable at cert
      simp only [hplan,Option.bind_some,← ty,found_field valid.keys.1.1 hgm] at cert
      cases hhd : g.grain.origins.head? with
      | none => rw [hhd] at cert; contradiction
      | some o0 =>
        rw [hhd] at cert; dsimp only at cert
        cases hp : certifiedPath p o0.plan p.plans.length j g.name ns with
        | none => rw [hp] at cert; contradiction
        | some pair =>
          obtain ⟨d',origKey⟩ := pair
          have eqd := certifiedPath_domain hp; subst eqd
          have eqp : o.plan = o0.plan :=
            certifiedPath_origins_plan hplan (ty ▸ found_field valid.keys.1.1 hgm) hp o ho
          rw [eqp] at equ hs1 hs2
          obtain ⟨t1,rows1,src1,hread1,hsrc1,hp1⟩ := spec.2.2.1 g hgm gnon coh o0.plan p.plans.length ns origKey hp
            o ho x1 x1m u equ hs1
          obtain ⟨t2,rows2,src2,hread2,hsrc2,hp2⟩ := spec.2.2.1 g hgm gnon coh o0.plan p.plans.length ns origKey hp
            o ho x2 x2m u equ hs2
          rw [hread1] at hread2; injection hread2 with hp'; injection hp' with ht hrows
          subst ht hrows
          rw [hsrc1] at hsrc2; injection hsrc2 with hsrc; subst hsrc
          have eqpay : (project b.ty.names ns x1.1).map Value.payload = (project b.ty.names ns x2.1).map Value.payload :=
            hp1.trans hp2.symm
          have eqproj : project b.ty.names ns x1.1 = project b.ty.names ns x2.1 :=
            project_eq_of_payloads valid.keys.1.1 (valid.keys.1.2 _ (indexed_mem x1m))
              (valid.keys.1.2 _ (indexed_mem x2m)) eqpay
          have km1 : (sel.map fun x => project b.ty.names ns x.1)[r1.2]? = some (project b.ty.names ns x1.1) := by
            rw [List.getElem?_map,hx1]; rfl
          have km2 : (sel.map fun x => project b.ty.names ns x.1)[r2.2]? = some (project b.ty.names ns x1.1) := by
            rw [List.getElem?_map,hx2,eqproj]; rfl
          exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj keyNd km1 km2)
    · simp only [hrec,Bool.false_eq_true,↓reduceIte] at cur coh ho hu1
      have hx1' : (retainedIndices (project (prior j).ty.names ns) (prior j).rows)[r1.2]? = some x1 := hx1
      simp only [planDeps,selectedIndices,through,atRow,hx1',Option.map_some,Option.getD_some] at hu1
      have eqx := spec.2.1 g hgm cur coh o ho x1 x1m x2 x2m u equ hu1 hs1 hs2
      subst eqx
      exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj selNd hx1 hx2)
  · intro f hf nonadd coh d fuel key origKey path o ho r hr u equ ⟨x,hx,hs⟩
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
      · cases hop
      · cases hop
      · simp only [recoveryParent] at hrec; cases hrec
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
        have hgm : g ∈ b.ty.fields := ty ▸ hg
        simp only [hne,Bool.true_and] at nonadd coh ho path'
        have gnon : g.grain.risk ≠ .nonAdditive := by
          split at nonadd
          · rename_i hr'; rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr').1]; decide
          · exact nonadd
        have fnam : (if (g.grain.risk == .fannedOut && recoverable p p.plans.length j g.name ns) = true
            then {g with grain := {g.grain with risk := .current}} else g).name = g.name := by split <;> rfl
        have forig : (if (g.grain.risk == .fannedOut && recoverable p p.plans.length j g.name ns) = true
            then {g with grain := {g.grain with risk := .current}} else g).grain.origins = g.grain.origins := by
          split <;> rfl
        rw [fnam] at path'
        rw [forig] at coh ho
        obtain ⟨st,rows,srcRow,hread,hsrc,hpx⟩ := spec.2.2.1 g hgm gnon coh d fuel key origKey path'
          o ho x (sub.subset (List.mem_of_getElem? hx)) u equ hs
        have rf : (firstPer (project b.ty.names ns) b.rows)[r.2]? = some r.1 := by
          simpa [b] using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
        have eqx1 : x.1 = r.1 := by
          rw [← erase,List.getElem?_map,hx] at rf
          exact Option.some.inj rf
        have namesEq : (pq.ty.fields.map fun f =>
            if Op.dedupe j ns != Op.distinct j && f.grain.risk == .fannedOut && recoverable p p.plans.length j f.name ns
            then {f with grain := {f.grain with risk := .current}} else f).map Field.name = b.ty.names := by
          rw [List.map_map,ty]
          apply List.map_congr_left
          intro x' _; simp only [Function.comp_apply]; split <;> rfl
        refine ⟨st,rows,srcRow,hread,hsrc,?_⟩
        dsimp only [TableTy.names]
        rw [namesEq,← eqx1]
        exact hpx
  · intro d s r u _ ⟨x,hx,hs⟩
    have bnd := (spec.2.2.2 d s x u (sub.subset (List.mem_of_getElem? hx)) hs).1
    exact ⟨by omega,fun eq => by omega⟩

theorem union_stream (a b) : preservesStream (.union a b) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨tx,ha,check⟩ := ok_bind check
  obtain ⟨ty,hb,check⟩ := ok_bind check
  obtain ⟨_,names,check⟩ := ok_bind check
  obtain ⟨ufs,hufs,check⟩ := ok_bind check
  cases check
  obtain ⟨pa,hpa,rfl,ta,xa,va⟩ := parents a _ ha
  obtain ⟨pb,hpb,rfl,tb,xb,vb⟩ := parents b _ hb
  simp only [evalPlan,xa,xb] at run; cases run
  simp only [require,beq_iff_eq] at names
  split at names <;> try contradiction
  rename_i sameNames
  obtain ⟨Sa,specA⟩ := va.stream
  obtain ⟨Sb,specB⟩ := vb.stream
  have lta := prior_lt ha
  have ltb := prior_lt hb
  let ba := prior a
  let bb := prior b
  let shift := nextStream ba.ty
  let streams := distinctStreams ufs
  have hlen : ba.ty.fields.length = bb.ty.fields.length := by
    rw [← ta,← tb] at sameNames
    simpa [TableTy.names] using congrArg List.length sameNames
  have pairName : ∀ fx fy, (fx,fy) ∈ ba.ty.fields.zip bb.ty.fields → fx.name = fy.name := by
    intro fx fy hxy
    obtain ⟨k,hk,eqxy⟩ := List.getElem_of_mem hxy
    simp only [List.getElem_zip] at eqxy
    have hkx : k < (prior a).ty.fields.length := by simp only [List.length_zip,ba,bb] at hk; omega
    have hky : k < (prior b).ty.fields.length := by simp only [List.length_zip,ba,bb] at hk; omega
    rw [← ta,← tb] at sameNames
    have hn := congrArg (fun l => l[k]?) sameNames
    simp only [TableTy.names,List.getElem?_map,List.getElem?_eq_getElem hkx,List.getElem?_eq_getElem hky,
      Option.map_some,Option.some.injEq] at hn
    have hxf : (prior a).ty.fields[k]'hkx = fx := congrArg Prod.fst eqxy
    have hyf : (prior b).ty.fields[k]'hky = fy := congrArg Prod.snd eqxy
    rw [← hxf,← hyf]
    exact hn
  have shiftEq : nextStream pa.ty = shift := congrArg nextStream ta.symm
  let Spre : Nat → Nat → IndexedRow → Occurrence → Prop := fun d s r u =>
    (r.2 < ba.rows.length ∧ s < shift ∧ ∃ x, ba.rows.zipIdx[r.2]? = some x ∧ Sa d s x u) ∨
    (ba.rows.length ≤ r.2 ∧ shift ≤ s ∧ ∃ y, bb.rows.zipIdx[r.2 - ba.rows.length]? = some y ∧ Sb d (s - shift) y u)
  refine ⟨fun d s' r u => ∃ s ∈ streams, streams.idxOf s = s' ∧ Spre d s r u,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    obtain ⟨uf,huf,rfl⟩ := List.mem_map.mp hf
    obtain ⟨⟨fx,fy⟩,hxy,hmk⟩ := mapped_ok hufs uf huf
    unfold unionField at hmk
    obtain ⟨_,_,hmk⟩ := ok_bind hmk
    have huf_eq : uf = Field.mk fx.name fx.ty (fx.label.join fy.label)
        (if fx.grain.risk == .current && fy.grain.risk == .current && disjointPlans fx.grain.origins fy.grain.origins
          then fx.grain.merge (shiftOrigins (nextStream pa.ty) fy.grain)
          else (fx.grain.merge (shiftOrigins (nextStream pa.ty) fy.grain)).fan) .raw := by
      cases hmk; rfl
    have hfx : fx ∈ ba.ty.fields := ta ▸ (List.of_mem_zip hxy).1
    have hfy : fy ∈ bb.ty.fields := tb ▸ (List.of_mem_zip hxy).2
    have sameNm : fx.name = fy.name := pairName fx fy (by rw [ta,tb]; exact hxy)
    have hufNm : uf.name = fx.name := by rw [huf_eq]
    have nonuf : uf.grain.risk ≠ .nonAdditive := nonadd
    have nonm : (fx.grain.merge (shiftOrigins (nextStream pa.ty) fy.grain)).risk ≠ .nonAdditive := by
      rw [huf_eq] at nonuf
      dsimp only at nonuf
      split at nonuf
      · exact nonuf
      · intro bad; exact nonuf (by simp [ColGrain.fan,bad,worst])
    obtain ⟨nonA,nonB⟩ := nonadd_worst nonm
    have horig : uf.grain.origins = orderedOrigins (fx.grain.origins ++ (shiftOrigins shift fy.grain).origins) := by
      rw [huf_eq]; dsimp only
      split <;> simp only [ColGrain.merge,ColGrain.fan,shiftEq]
    have hru := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
    have rlt : r.2 < ba.rows.length + bb.rows.length := by
      have := (List.getElem?_eq_some_iff.mp hru).1; simpa [ba,bb] using this
    by_cases hside : r.2 < ba.rows.length
    · have lta' : r.2 < (ba.rows.zipIdx.map (ba.deps fx.name)).length := by simpa using hside
      have hxz : ba.rows.zipIdx[r.2]? = some (ba.rows[r.2]'hside,r.2) := by
        rw [List.getElem?_eq_getElem (by simpa using hside),List.getElem_zipIdx]; simp
      have hu' : u ∈ ba.deps fx.name (ba.rows[r.2]'hside,r.2) := by
        change u ∈ atRow (ba.rows.zipIdx.map (ba.deps uf.name) ++ bb.rows.zipIdx.map (bb.deps uf.name)) id r at hu
        rw [hufNm] at hu
        simp only [atRow,List.getElem?_append_left lta',List.getElem?_map,hxz,
          Option.map_some,Option.getD_some,id_eq] at hu
        exact hu
      obtain ⟨ox,hox,ep,hs⟩ := specA.1 fx hfx nonA _ (List.mem_of_getElem? hxz) u hu'
      have oxin : ox ∈ uf.grain.origins := by
        rw [horig]; exact mem_orderedOrigins.mpr (List.mem_append_left _ hox)
      have osmem : ox.stream ∈ streams := distinctStreams_mem huf oxin
      exact ⟨{ox with stream := streams.idxOf ox.stream},mem_canonicalizeField_origins.mpr ⟨ox,oxin,rfl⟩,
        ep,ox.stream,osmem,rfl,.inl ⟨hside,nextStream_gt hfx hox,_,hxz,hs⟩⟩
    · have ge : ba.rows.length ≤ r.2 := Nat.le_of_not_lt hside
      have ltb' : r.2 - ba.rows.length < bb.rows.length := by omega
      have ge' : (ba.rows.zipIdx.map (ba.deps fx.name)).length ≤ r.2 := by simpa using ge
      have hyz : bb.rows.zipIdx[r.2 - ba.rows.length]? = some (bb.rows[r.2 - ba.rows.length]'ltb',r.2 - ba.rows.length) := by
        rw [List.getElem?_eq_getElem (by simpa using ltb'),List.getElem_zipIdx]; simp
      have hu' : u ∈ bb.deps fy.name (bb.rows[r.2 - ba.rows.length]'ltb',r.2 - ba.rows.length) := by
        change u ∈ atRow (ba.rows.zipIdx.map (ba.deps uf.name) ++ bb.rows.zipIdx.map (bb.deps uf.name)) id r at hu
        rw [hufNm] at hu
        simp only [atRow,List.getElem?_append_right ge',List.length_map,List.length_zipIdx,
          List.getElem?_map,hyz,Option.map_some,Option.getD_some,id_eq] at hu
        rwa [sameNm] at hu
      obtain ⟨oy,hoy,ep,hs⟩ := specB.1 fy hfy nonB _ (List.mem_of_getElem? hyz) u hu'
      let o1 : Origin := {oy with stream := oy.stream + shift}
      have o1in : o1 ∈ uf.grain.origins := by
        rw [horig]; exact mem_orderedOrigins.mpr (List.mem_append_right _ (mem_shiftOrigins.mpr ⟨oy,hoy,rfl⟩))
      have osmem : o1.stream ∈ streams := distinctStreams_mem huf o1in
      exact ⟨{o1 with stream := streams.idxOf o1.stream},mem_canonicalizeField_origins.mpr ⟨o1,o1in,rfl⟩,
        ep,o1.stream,osmem,rfl,.inr ⟨ge,Nat.le_add_left shift oy.stream,_,hyz,by simpa [o1] using hs⟩⟩
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 ⟨s1,hs1m,e1,hp1⟩ ⟨s2,hs2m,e2,hp2⟩
    obtain ⟨uf,huf,rfl⟩ := List.mem_map.mp hf
    have cohuf : coherentOrigins uf.grain.origins = true := by
      rwa [coherentOrigins_canonicalize (fun o' ho' => distinctStreams_mem huf ho')] at coh
    obtain ⟨o1,ho1,rfl⟩ := mem_canonicalizeField_origins.mp ho
    have s1eq : s1 = o1.stream := idxOf_inj hs1m (distinctStreams_mem huf ho1) e1
    have s2eq : s2 = o1.stream := idxOf_inj hs2m (distinctStreams_mem huf ho1) e2
    subst s1eq s2eq
    obtain ⟨⟨fx,fy⟩,hxy,hmk⟩ := mapped_ok hufs uf huf
    unfold unionField at hmk
    obtain ⟨_,_,hmk⟩ := ok_bind hmk; cases hmk
    have hfx : fx ∈ ba.ty.fields := ta ▸ (List.of_mem_zip hxy).1
    have hfy : fy ∈ bb.ty.fields := tb ▸ (List.of_mem_zip hxy).2
    have sameNm : fx.name = fy.name := pairName fx fy (by rw [ta,tb]; exact hxy)
    dsimp only at cur cohuf ho1 hu1
    split at cur
    · rename_i keep
      rw [ite_eq_left keep] at cohuf ho1
      simp only [Bool.and_eq_true,beq_iff_eq] at keep
      obtain ⟨⟨curA,curB⟩,_⟩ := keep
      simp only [ColGrain.merge,mem_orderedOrigins,List.mem_append,← ta] at ho1
      rcases ho1 with hox|hoy
      · have slt : o1.stream < shift := nextStream_gt hfx hox
        rcases hp1 with ⟨hside1,_,x1,hx1,hsa1⟩|⟨_,hge,_⟩
        · rcases hp2 with ⟨_,_,x2,hx2,hsa2⟩|⟨_,hge,_⟩
          · have cohA : coherentOrigins fx.grain.origins = true :=
              coherentOrigins_subset (fun o' ho' => mem_orderedOrigins.mpr (List.mem_append_left _ ho')) cohuf
            have hlt1 : r1.2 < (ba.rows.zipIdx.map (ba.deps fx.name)).length := by simpa using hside1
            have hu1' : u ∈ ba.deps fx.name x1 := by
              change u ∈ atRow (ba.rows.zipIdx.map (ba.deps fx.name) ++ bb.rows.zipIdx.map (bb.deps fx.name)) id r1 at hu1
              simp only [atRow,List.getElem?_append_left hlt1,List.getElem?_map,hx1,
                Option.map_some,Option.getD_some,id_eq] at hu1
              exact hu1
            have eqx := specA.2.1 fx hfx curA cohA o1 hox x1 (List.mem_of_getElem? hx1)
              x2 (List.mem_of_getElem? hx2) u equ hu1' hsa1 hsa2
            subst eqx
            exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj (zipIdx_nodup _) hx1 hx2)
          · omega
        · omega
      · obtain ⟨oy,hoy',heqo⟩ := mem_shiftOrigins.mp hoy
        have sge : shift ≤ o1.stream := by rw [heqo]; exact Nat.le_add_left shift oy.stream
        rcases hp1 with ⟨_,hlt,_⟩|⟨ge1,_,y1,hy1,hsb1⟩
        · omega
        · rcases hp2 with ⟨_,hlt,_⟩|⟨ge2,_,y2,hy2,hsb2⟩
          · omega
          · have cohBs : coherentOrigins (shiftOrigins shift fy.grain).origins = true :=
              coherentOrigins_subset (fun o' ho' => mem_orderedOrigins.mpr (List.mem_append_right _ (by rwa [shiftEq]))) cohuf
            have cohB : coherentOrigins fy.grain.origins = true := by rwa [coherentOrigins_shift] at cohBs
            have eqp : o1.plan = oy.plan := by rw [heqo]
            have eqs : o1.stream - shift = oy.stream := by rw [heqo]; dsimp only [shift,ba]; omega
            have ge1' : (ba.rows.zipIdx.map (ba.deps fx.name)).length ≤ r1.2 := by simpa using ge1
            have hu1' : u ∈ bb.deps fy.name y1 := by
              change u ∈ atRow (ba.rows.zipIdx.map (ba.deps fx.name) ++ bb.rows.zipIdx.map (bb.deps fx.name)) id r1 at hu1
              simp only [atRow,List.getElem?_append_right ge1',List.length_map,List.length_zipIdx,
                List.getElem?_map,hy1,Option.map_some,Option.getD_some,id_eq] at hu1
              rwa [sameNm] at hu1
            have eqy := specB.2.1 fy hfy curB cohB oy hoy' y1 (List.mem_of_getElem? hy1)
              y2 (List.mem_of_getElem? hy2) u (equ.trans eqp) hu1'
              (by rwa [eqp,eqs] at hsb1) (by rwa [eqp,eqs] at hsb2)
            subst eqy
            have diff := nodup_getElem?_inj (zipIdx_nodup _) hy1 hy2
            exact zipIdx_eq_of_snd hr1 hr2 (by omega)
    · exact False.elim (fan_inactive _ cur)
  · intro f hf _ coh d fuel key origKey path _ _ _ _ _ _ _
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨a',b',hop,_,_,pathA,pathB⟩|⟨_,_,_,hrec,_⟩
      · cases hop
      · cases hop
        obtain ⟨uf,huf,rfl⟩ := List.mem_map.mp hf
        have cohuf : coherentOrigins uf.grain.origins = true := by
          rwa [coherentOrigins_canonicalize (fun o' ho' => distinctStreams_mem huf ho')] at coh
        obtain ⟨⟨fx,fy⟩,hxy,hmk⟩ := mapped_ok hufs uf huf
        unfold unionField at hmk
        obtain ⟨_,_,hmk⟩ := ok_bind hmk
        have huf_eq : uf = Field.mk fx.name fx.ty (fx.label.join fy.label)
            (if fx.grain.risk == .current && fy.grain.risk == .current && disjointPlans fx.grain.origins fy.grain.origins
              then fx.grain.merge (shiftOrigins (nextStream pa.ty) fy.grain)
              else (fx.grain.merge (shiftOrigins (nextStream pa.ty) fy.grain)).fan) .raw := by
          cases hmk; rfl
        have hfx : fx ∈ ba.ty.fields := ta ▸ (List.of_mem_zip hxy).1
        have hfy : fy ∈ bb.ty.fields := tb ▸ (List.of_mem_zip hxy).2
        have sameNm : fx.name = fy.name := pairName fx fy (by rw [ta,tb]; exact hxy)
        have hufNm : uf.name = fx.name := by rw [huf_eq]
        have fda : pa.ty.fields.find? (·.name == fx.name) = some fx := ta ▸ found_field va.keys.1.1 hfx
        have fdb : pb.ty.fields.find? (·.name == fy.name) = some fy := tb ▸ found_field vb.keys.1.1 hfy
        change certifiedPath p d fuel a uf.name key = some (d, origKey) at pathA
        change certifiedPath p d fuel b uf.name key = some (d, origKey) at pathB
        rw [hufNm] at pathA pathB
        have neA : fx.grain.origins ≠ [] := by
          cases fuel <;> try contradiction
          obtain ⟨fx',hfd',hne⟩ := (path_info hpa pathA).2.1
          change pa.ty.fields.find? (·.name == fx.name) = some fx' at hfd'
          rw [fda] at hfd'; cases hfd'; exact hne
        have neB : fy.grain.origins ≠ [] := by
          cases fuel <;> try contradiction
          obtain ⟨fy',hfd',hne⟩ := (path_info hpb pathB).2.1
          change pb.ty.fields.find? (·.name == fx.name) = some fy' at hfd'
          rw [sameNm,fdb] at hfd'; cases hfd'; exact hne
        cases hxa : fx.grain.origins with
        | nil => exact False.elim (neA hxa)
        | cons ox _ =>
          cases hxb : fy.grain.origins with
          | nil => exact False.elim (neB hxb)
          | cons oy _ =>
            have hox : ox ∈ fx.grain.origins := by rw [hxa]; exact List.mem_cons_self
            have hoy : oy ∈ fy.grain.origins := by rw [hxb]; exact List.mem_cons_self
            have dA : ox.plan = d := certifiedPath_origins_plan hpa fda pathA ox hox
            have dB : oy.plan = d := certifiedPath_origins_plan hpb fdb (sameNm ▸ pathB) oy hoy
            have horig : uf.grain.origins = orderedOrigins (fx.grain.origins ++ (shiftOrigins shift fy.grain).origins) := by
              rw [huf_eq]; dsimp only
              split <;> simp only [ColGrain.merge,ColGrain.fan,shiftEq]
            rw [horig] at cohuf
            have eqs := coherentOrigins_iff.mp cohuf ox (mem_orderedOrigins.mpr (List.mem_append_left _ hox))
              {oy with stream := oy.stream + shift}
              (mem_orderedOrigins.mpr (List.mem_append_right _ (mem_shiftOrigins.mpr ⟨oy,hoy,rfl⟩)))
              (dA.trans dB.symm)
            have slt : ox.stream < shift := nextStream_gt hfx hox
            dsimp only at eqs
            omega
      · simp [recoveryParent] at hrec
  · intro d s' r u _ ⟨s,_,_,hpre⟩
    rcases hpre with ⟨_,_,x,hx,hs⟩|⟨_,_,y,hy,hs⟩
    · have bnd := (specA.2.2.2 d s x u (List.mem_of_getElem? hx) hs).1
      exact ⟨by omega,fun eq => by omega⟩
    · have bnd := (specB.2.2.2 d (s - shift) y u (List.mem_of_getElem? hy) hs).1
      exact ⟨by omega,fun eq => by omega⟩

end DanaCore
