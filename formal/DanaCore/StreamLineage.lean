import DanaCore.JoinAncestry

namespace DanaCore

theorem zipIdx_eq_of_snd {α : Type} {xs : List α} {r1 r2 : α × Nat}
    (h1 : r1 ∈ xs.zipIdx) (h2 : r2 ∈ xs.zipIdx) (eq : r1.2 = r2.2) : r1 = r2 := by
  have f1 : xs[r1.2]? = some r1.1 := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp h1).2
  have f2 : xs[r2.2]? = some r2.1 := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp h2).2
  rw [eq,f2] at f1
  cases r1; cases r2
  simp only [Prod.mk.injEq]
  exact ⟨(Option.some.inj f1).symm,eq⟩

theorem nodup_getElem?_inj {α : Type} {xs : List α} (nd : xs.Nodup) {i j : Nat} {x : α}
    (hi : xs[i]? = some x) (hj : xs[j]? = some x) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi
        exact False.elim (fresh (List.mem_of_getElem? hj))
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
        subst hj
        exact False.elim (fresh (List.mem_of_getElem? hi))
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact congrArg Nat.succ (ih tail hi hj)

theorem selected_nodup {α : Type} {xs ys : List α} (nd : xs.Nodup) (sub : selected xs ys) : ys.Nodup := by
  obtain ⟨zs,hs,hp⟩ := sub
  exact hp.nodup_iff.mp (hs.nodup nd)

theorem prior_lt {p : Program} {i j : Nat} {t : TableTy} (h : priorTy p i j = .ok t) : j < i := by
  unfold priorTy at h
  cases hk : (p.plans.take i)[j]? with
  | none => rw [hk] at h; cases h
  | some q =>
    have lt := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.length_take] at lt
    omega

theorem filterMap_nodup_getElem?_inj {α β : Type} {f : α → Option β} {xs : List α}
    (nd : (xs.filterMap f).Nodup) {i j : Nat} {a b : α} {y : β}
    (hi : xs[i]? = some a) (hj : xs[j]? = some b) (fa : f a = some y) (fb : f b = some y) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi
        simp only [List.filterMap_cons,fa,List.nodup_cons] at nd
        have mem : y ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨b,List.mem_of_getElem? hj,fb⟩
        exact False.elim (nd.1 mem)
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
        subst hj
        simp only [List.filterMap_cons,fb,List.nodup_cons] at nd
        have mem : y ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨a,List.mem_of_getElem? hi,fa⟩
        exact False.elim (nd.1 mem)
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        have nd' : (xs.filterMap f).Nodup := by
          simp only [List.filterMap_cons] at nd
          cases hf : f x with
          | none => rw [hf] at nd; exact nd
          | some _ => rw [hf] at nd; exact (List.nodup_cons.mp nd).2
        exact congrArg Nat.succ (ih nd' hi hj)

theorem read_intro_eq {p ctx i t j arm} (checked : check p ctx = .ok ())
    (plan : p.plans[i]? = some ⟨t,.read j arm⟩) : introIndex p j arm = some i := by
  have hdr : checkHeader p ctx = .ok () := by
    unfold check checkGraph at checked
    cases h : checkHeader p ctx with
    | error _ => rw [h] at checked; cases checked
    | ok _ => rfl
  unfold checkHeader at hdr
  obtain ⟨_,_,hdr⟩ := ok_bind hdr
  have hnum : numbering p = .ok () := by
    cases ctx with
    | none => exact hdr
    | some c =>
      dsimp only at hdr
      obtain ⟨_,_,hdr⟩ := ok_bind hdr
      obtain ⟨_,_,hdr⟩ := ok_bind hdr
      obtain ⟨_,_,hdr⟩ := ok_bind hdr
      exact hdr
  unfold numbering at hnum
  obtain ⟨_,_,hnum⟩ := ok_bind hnum
  simp only [require] at hnum
  split at hnum <;> try contradiction
  rename_i readsNd
  have nd : (p.plans.filterMap fun q => match q.op with | .read j a => some (j,a) | _ => none).Nodup :=
    of_decide_eq_true readsNd
  cases h : introIndex p j arm with
  | none =>
    have no := List.findIdx?_eq_none_iff.mp h _ (List.mem_of_getElem? plan)
    change (Op.read j arm == Op.read j arm) = false at no
    simp [BEq.beq,instBEqOp.beq] at no
    split at no <;> contradiction
  | some k =>
    have hk := List.findIdx?_eq_some_iff_getElem.mp h
    obtain ⟨hlt,hpred,_⟩ := hk
    have qk : p.plans[k]? = some (p.plans[k]'hlt) := List.getElem?_eq_getElem hlt
    have opk : (p.plans[k]'hlt).op = .read j arm := by
      change ((p.plans[k]'hlt).op == .read j arm) = true at hpred
      cases hop : (p.plans[k]'hlt).op <;> rw [hop] at hpred <;> try contradiction
      rename_i j' arm'
      simp only [BEq.beq,instBEqOp.beq] at hpred
      split at hpred <;> try contradiction
      simp only [Bool.and_eq_true] at hpred
      rw [of_decide_eq_true hpred.1,of_decide_eq_true hpred.2]
    have eqki : k = i := filterMap_nodup_getElem?_inj nd qk plan (by rw [opk]) rfl
    rw [eqki]

theorem read_stream {p ctx i t j arm s inputs bags perms macs rows prior}
    (checked : check p ctx = .ok ())
    (plan : p.plans[i]? = some ⟨t,.read j arm⟩) (src : p.sources[j]? = some s)
    (inferred : inferPlan p i (.read j arm) ctx = .ok t)
    (run : evalPlan p i ⟨t,.read j arm⟩ inputs bags perms macs = .ok rows) :
    ∃ S, streamSpec p inputs i ⟨t,rows,planDeps p i (.read j arm) perms prior⟩ S := by
  have hintro := read_intro_eq checked plan
  obtain ⟨fields,bad,_⟩ := source_schema ((graph_checked checked).1 (s,j)
    (by simp [List.mem_zipIdx_iff_le_and_getElem?_sub,src]))
  have ty := read_type p i ctx j arm t s src inferred
  refine ⟨fun d st r u => d = i ∧ st = 0 ∧ u = ⟨i,r.2⟩,?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf _ r _ u hu
    simp only [planDeps,hintro,Option.getD_some,baseOccurrence,List.mem_singleton] at hu
    subst hu
    cases arm with
    | ok =>
      simp only [beq_self_eq_true,↓reduceIte] at ty
      subst ty
      change f ∈ s.ty.accepted.fields at hf
      rw [fields] at hf
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
      cases s.ty.accepted.grain.keys with
      | nil => exact ⟨⟨i,0,[]⟩,by simp [hintro],rfl,rfl,rfl,rfl⟩
      | cons k ks => exact ⟨⟨i,0,k⟩,by simp [hintro],rfl,rfl,rfl,rfl⟩
    | bad =>
      simp only [beq_iff_eq,reduceCtorEq,↓reduceIte] at ty
      obtain ⟨q,hq,rfl⟩ := ty
      rw [bad] at hq
      unfold declaredQuarantine at hq
      split at hq <;> try contradiction
      cases hq
      simp only [List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hf
      obtain ⟨nm,_,rfl⟩ := hf
      exact ⟨⟨i,0,["line"]⟩,by simp [hintro],rfl,rfl,rfl,rfl⟩
  · intro f _ _ _ _ _ r1 hr1 r2 hr2 u _ _ h1 h2
    have eq2 : r1.2 = r2.2 := congrArg Occurrence.index (h1.2.2.symm.trans h2.2.2)
    exact zipIdx_eq_of_snd hr1 hr2 eq2
  · intro f _ _ _ d fuel key origKey path _ _ r hr u _ hs
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,edge⟩ := path_info plan path
      rcases edge with ⟨j',heq,hintro',rfl⟩|⟨_,_,heq,_⟩|⟨_,_,_,hrec,_⟩
      · cases heq
        rw [hintro] at hintro'
        cases hintro'
        simp only [evalPlan] at run
        cases hin : inputs[j]? with
        | none => rw [hin] at run; cases run
        | some pair =>
          rw [hin] at run
          cases run
          have hread : readSourceRows p inputs i = some (t,pair.1) := by
            simp [readSourceRows,plan,hin]
          have hrow : pair.1[r.2]? = some r.1 := by
            simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
          rw [hs.2.2]
          exact ⟨t,pair.1,r.1,hread,hrow,rfl⟩
      · cases heq
      · simp [recoveryParent] at hrec
  · intro d st r _ _ hs
    exact ⟨Nat.le_of_eq hs.1,fun _ => hs.2⟩

def preservesStream (op : Op) :=
  ∀ p i ctx t q_ty inputs bags perms macs ys prior,
    check p ctx = .ok () → p.plans[i]? = some ⟨q_ty,op⟩ → q_ty.fields = t.fields →
    lineageParents p inputs i bags prior → typedBag t ys →
    inferRaw p i op ctx = .ok t →
    evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys →
    ∃ S, streamSpec p inputs i ⟨t,ys,planDeps p i op perms prior⟩ S

def samePlanStreams (a b : List Origin) : Prop :=
  (∀ o ∈ a, ∃ o' ∈ b, o'.plan = o.plan ∧ o'.stream = o.stream) ∧
  (∀ o' ∈ b, ∃ o ∈ a, o.plan = o'.plan ∧ o.stream = o'.stream)

theorem coherentOrigins_of_samePlanStreams {a b : List Origin} (h : samePlanStreams a b)
    (coh : coherentOrigins b = true) : coherentOrigins a = true := by
  rw [coherentOrigins_iff] at coh ⊢
  intro o1 h1 o2 h2 eqp
  obtain ⟨p1,hp1,ep1,es1⟩ := h.1 o1 h1
  obtain ⟨p2,hp2,ep2,es2⟩ := h.1 o2 h2
  have := coh p1 hp1 p2 hp2 (ep1.trans (eqp.trans ep2.symm))
  exact es1.symm.trans (this.trans es2)

theorem reindex_stream {p inputs i j t ys deps b xs Sj} (lt : j < i)
    (spec : streamSpec p inputs j b Sj) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ b.rows.zipIdx) (size : ys.length = xs.length)
    (fields : ∀ f ∈ t.fields, f.grain.risk ≠ .nonAdditive →
      ∃ g ∈ b.ty.fields, g.grain.risk = f.grain.risk ∧ samePlanStreams g.grain.origins f.grain.origins ∧
        (∀ r ∈ ys.zipIdx, deps f.name r = atRow xs (b.deps g.name) r) ∧
        (∀ d fuel key origKey, certifiedPath p d fuel i f.name key = some (d, origKey) →
          ∃ fuel' k, certifiedPath p d fuel' j g.name k = some (d, origKey) ∧
            ∀ r ∈ ys.zipIdx, ∀ x, xs[r.2]? = some x →
              (project t.names key r.1).map Value.payload =
                (project b.ty.names k x.1).map Value.payload)) :
    streamSpec p inputs i ⟨t,ys,deps⟩ (fun d s r u => ∃ x, xs[r.2]? = some x ∧ Sj d s x u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf nonadd r hr u hu
    dsimp only at hr hu
    obtain ⟨g,hg,hrisk,hsame,hdep,_⟩ := fields f hf nonadd
    rw [hdep r hr] at hu
    obtain ⟨x,hx,hidx,_⟩ := indexed_origin size hr
    simp only [atRow,hidx,Option.map_some,Option.getD_some] at hu
    obtain ⟨o,ho,ep,hs⟩ := spec.1 g hg (hrisk.symm ▸ nonadd) x (sub x hx) u hu
    obtain ⟨o',ho',ep',es'⟩ := hsame.1 o ho
    exact ⟨o',ho',ep'.trans ep,x,hidx,by rwa [ep',es']⟩
  · intro f hf cur coh o ho r1 hr1 r2 hr2 u equ hu1 ⟨x1,hx1,hs1⟩ ⟨x2,hx2,hs2⟩
    have nonadd : f.grain.risk ≠ .nonAdditive := by rw [cur]; decide
    obtain ⟨g,hg,hrisk,hsame,hdep,_⟩ := fields f hf nonadd
    obtain ⟨og,hog,epg,esg⟩ := hsame.2 o ho
    have cohg := coherentOrigins_of_samePlanStreams hsame coh
    have x1m := sub x1 (List.mem_of_getElem? hx1)
    have x2m := sub x2 (List.mem_of_getElem? hx2)
    dsimp only at hu1
    rw [hdep r1 hr1] at hu1
    simp only [atRow,hx1,Option.map_some,Option.getD_some] at hu1
    have eqx := spec.2.1 g hg (hrisk.trans cur) cohg og hog x1 x1m x2 x2m u (equ.trans epg.symm) hu1
      (by rwa [epg,esg]) (by rwa [epg,esg])
    subst eqx
    exact zipIdx_eq_of_snd hr1 hr2 (nodup_getElem?_inj nd hx1 hx2)
  · intro f hf nonadd coh d fuel key origKey path o ho r hr u equ ⟨x,hx,hs⟩
    obtain ⟨g,hg,hrisk,hsame,_,hcert⟩ := fields f hf nonadd
    obtain ⟨fuel',k,path',hproj⟩ := hcert d fuel key origKey path
    obtain ⟨og,hog,_,esg⟩ := hsame.2 o ho
    have cohg := coherentOrigins_of_samePlanStreams hsame coh
    obtain ⟨st,rows,srcRow,hread,hsrc,hpx⟩ := spec.2.2.1 g hg (hrisk.symm ▸ nonadd) cohg
      d fuel' k origKey path' og hog x (sub x (List.mem_of_getElem? hx)) u equ (by rwa [esg])
    exact ⟨st,rows,srcRow,hread,hsrc,(hproj r hr x hx).trans hpx⟩
  · intro d s r u hr ⟨x,hx,hs⟩
    have bound := (spec.2.2.2 d s x u (sub x (List.mem_of_getElem? hx)) hs).1
    exact ⟨by omega,fun eq => by omega⟩

theorem retain_samePlanStreams (ns : List String) (g : ColGrain) :
    samePlanStreams g.origins
      (orderedOrigins (g.origins.map fun o => if subsetNames o.determinant ns then o else {o with determinant := []})) := by
  constructor
  · intro o ho
    refine ⟨_,mem_orderedOrigins.mpr (List.mem_map_of_mem ho),?_⟩
    split <;> exact ⟨rfl,rfl⟩
  · intro o' ho'
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp (mem_orderedOrigins.mp ho')
    refine ⟨o,ho,?_⟩
    split <;> exact ⟨rfl,rfl⟩

theorem selection_stream (op j) (simple : simpleSelection op = some j)
    (edge : ∀ p n key, recoveryParent p n key op = some (j,n,key))
    (deps : ∀ p i perms prior, planDeps p i op perms prior =
      through (selectedIndices i op (prior j).ty (prior j).rows perms) (prior j).deps)
    (info : ∀ p i t ctx, inferRaw p i op ctx = .ok t →
      ∃ a, priorTy p i j = .ok a ∧ t.names = a.names ∧
        ∀ f ∈ t.fields, ∃ g ∈ a.fields, g.name = f.name ∧ g.grain = f.grain) :
    preservesStream op := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan qeq parents _ check run
  obtain ⟨a,h,names,same⟩ := info p i t ctx check
  obtain ⟨_,pq,rfl,ty,lookup,valid⟩ := parents j _ h
  obtain ⟨sub,eq⟩ := exact_selection simple pq lookup run
  obtain ⟨Sj,spec⟩ := valid.stream
  rw [← ty] at sub eq names same
  refine ⟨_,reindex_stream (prior_lt h) spec (selected_nodup (zipIdx_nodup _) sub)
    (fun x hx => by obtain ⟨_,k,pm⟩ := sub; exact k.subset (pm.mem_iff.mpr hx))
    (by simpa using (congrArg List.length eq).symm) ?_⟩
  intro f hf _
  obtain ⟨g,hg,gn,gg⟩ := same f hf
  refine ⟨g,hg,by rw [gg],⟨fun o ho => ⟨o,gg ▸ ho,rfl,rfl⟩,fun o ho => ⟨o,gg.symm ▸ ho,rfl,rfl⟩⟩,
    fun r _ => by simp [deps,through,gn],?_⟩
  intro d fuel key origKey path
  cases fuel with
  | zero => simp [certifiedPath] at path
  | succ fuel =>
    obtain ⟨_,_,br⟩ := path_info plan path
    rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
    · cases simpleSelection_ne : simpleSelection op <;> rw [simpleSelection_ne] at simple
      · cases simple
      · cases hop; simp [simpleSelection] at simpleSelection_ne
    · cases hop; simp [simpleSelection] at simple
    · rw [edge] at hrec
      cases hrec
      refine ⟨fuel,key,by simpa [gn] using path',?_⟩
      intro r hr x hx
      have rf : ys[r.2]? = some r.1 := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
      have xr : ys[r.2]? = some x.1 := by rw [← eq,List.getElem?_map,hx]; rfl
      rw [rf] at xr
      have eq1 : r.1 = x.1 := Option.some.inj xr
      rw [eq1,names]

theorem where_stream (j e) : preservesStream (.where j e) := by
  apply selection_stream _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h; obtain ⟨_,_,h⟩ := ok_bind h; cases h
  exact ⟨_,prior,rfl,fun f hf => ⟨f,hf,rfl,rfl⟩⟩

theorem sort_stream (j os) : preservesStream (.sort j os) := by
  apply selection_stream _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h; repeat obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  exact ⟨_,prior,rfl,fun f hf => ⟨f,hf,rfl,rfl⟩⟩

theorem limit_stream (j n) : preservesStream (.limit j n) := by
  apply selection_stream _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h; cases h
  exact ⟨_,prior,rfl,fun f hf => ⟨f,hf,rfl,rfl⟩⟩

theorem distinct_stream (j) : preservesStream (.distinct j) := by
  apply selection_stream _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx h
  simp only [inferRaw] at h
  obtain ⟨_,prior,h⟩ := ok_bind h; repeat obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  have eq : (Op.distinct j != Op.distinct j) = false := by change (!(j == j)) = false; simp
  refine ⟨_,prior,?_,?_⟩
  · rw [TableTy.names,List.map_map]; apply List.map_congr_left; intro f _; simp [eq]
  · intro f hf; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf; exact ⟨x,hx,by simp [eq],by simp [eq]⟩

theorem shuffle_stream (j) : preservesStream (.shuffle j) := by
  apply selection_stream _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx check
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  exact ⟨_,(prior_found h).1,rfl,fun f hf => ⟨f,hf,rfl,rfl⟩⟩

theorem declassify_stream (j n reason) : preservesStream (.declassify j n reason) := by
  apply selection_stream _ j rfl (by intros; rfl) (by intros; rfl)
  intro p i t ctx check
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  refine ⟨_,(prior_found h).1,?_,?_⟩
  · rw [TableTy.names,List.map_map]; apply List.map_congr_left; intro f _; simp only [Function.comp_apply]; split <;> rfl
  · intro f hf; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf; exact ⟨x,hx,by split <;> rfl,by split <;> rfl⟩

theorem select_stream (j ns) : preservesStream (.select j ns) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan qeq parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,labels,check⟩ := ok_bind check
  obtain ⟨_,labels,_⟩ := ok_bind labels
  obtain ⟨fs,found,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hplan,lookup] at run; cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  have subNames : (retain {pq.ty with fields := fs} ns).names ⊆ (prior j).ty.names := by
    rw [retain_names,TableTy.names,(lookup_all _ _ _ found).1,ty]
    exact label_names labels
  refine ⟨_,reindex_stream (prior_lt h) spec (zipIdx_nodup _) (fun _ hx => hx) (by simp) ?_⟩
  intro f hf _
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have hit := (lookup_all _ _ _ found).2 g hg
  have hgm : g ∈ (prior j).ty.fields := by
    unfold TableTy.lookup at hit
    cases hfd : pq.ty.fields.find? (·.name == g.name) with
    | none => rw [hfd] at hit; cases hit
    | some g' =>
      rw [hfd] at hit; injection hit with hge; subst hge
      exact ty ▸ List.mem_of_find?_eq_some hfd
  refine ⟨g,hgm,rfl,retain_samePlanStreams ns g.grain,fun _ _ => rfl,?_⟩
  intro d fuel key origKey path
  cases fuel with
  | zero => simp [certifiedPath] at path
  | succ fuel =>
    obtain ⟨keep,_,br⟩ := path_info plan path
    rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
    · cases hop
    · cases hop
    · cases hrec
      have keep' : key ⊆ (retain {pq.ty with fields := fs} ns).names := by
        simpa [TableTy.names,qeq] using keep
      refine ⟨fuel,key,path',?_⟩
      intro r hr x hx
      have rf : ((prior j).rows.map (project pq.ty.names (retain {pq.ty with fields := fs} ns).names))[r.2]? = some r.1 := by
        simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
      have ltx : r.2 < (prior j).rows.length := by
        have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
      have eqx : x = ((prior j).rows[r.2]'ltx,r.2) := by
        rw [List.getElem?_eq_getElem (by simpa using ltx),List.getElem_zipIdx] at hx
        simpa using (Option.some.inj hx).symm
      have eqr : r.1 = project (prior j).ty.names (retain {pq.ty with fields := fs} ns).names x.1 := by
        rw [List.getElem?_map,List.getElem?_eq_getElem ltx] at rf
        have := Option.some.inj rf
        rw [eqx,ty]
        exact this.symm
      rw [eqr]
      apply project_eq_congr
      intro m hm
      exact lookup_project (row_width (valid.keys.1.2 _ (indexed_mem (List.mem_of_getElem? hx)))) subNames (keep' hm)

theorem drop_stream (j ns) : preservesStream (.drop j ns) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan qeq parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨pq,hplan,rfl,ty,lookup,valid⟩ := parents j _ h
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,hplan,lookup] at run; cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  let kept := pq.ty.fields.filter fun f => !ns.contains f.name
  have subNames : (retain {pq.ty with fields := kept} (kept.map Field.name)).names ⊆ (prior j).ty.names := by
    rw [retain_names,ty]
    intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_filter.mp hf).1
  refine ⟨_,reindex_stream (prior_lt h) spec (zipIdx_nodup _) (fun _ hx => hx) (by simp) ?_⟩
  intro f hf _
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  refine ⟨g,ty ▸ (List.mem_filter.mp hg).1,rfl,retain_samePlanStreams _ g.grain,fun _ _ => rfl,?_⟩
  intro d fuel key origKey path
  cases fuel with
  | zero => simp [certifiedPath] at path
  | succ fuel =>
    obtain ⟨keep,_,br⟩ := path_info plan path
    rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
    · cases hop
    · cases hop
    · cases hrec
      have keep' : key ⊆ (retain {pq.ty with fields := kept} (kept.map Field.name)).names := by
        rw [TableTy.names,← qeq]; exact keep
      refine ⟨fuel,key,path',?_⟩
      intro r hr x hx
      have rf : ((prior j).rows.map (project pq.ty.names (retain {pq.ty with fields := kept} (kept.map Field.name)).names))[r.2]? = some r.1 := by
        have hmem := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
        simpa [kept,Nat.sub_zero] using hmem
      have ltx : r.2 < (prior j).rows.length := by
        have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
      have eqx : x = ((prior j).rows[r.2]'ltx,r.2) := by
        rw [List.getElem?_eq_getElem (by simpa using ltx),List.getElem_zipIdx] at hx
        simpa using (Option.some.inj hx).symm
      have eqr : r.1 = project (prior j).ty.names (retain {pq.ty with fields := kept} (kept.map Field.name)).names x.1 := by
        rw [List.getElem?_map,List.getElem?_eq_getElem ltx] at rf
        have := Option.some.inj rf
        rw [eqx,ty]
        exact this.symm
      rw [eqr]
      apply project_eq_congr
      intro m hm
      exact lookup_project (row_width (valid.keys.1.2 _ (indexed_mem (List.mem_of_getElem? hx)))) subNames (keep' hm)

theorem rename_stream (j pairs) : preservesStream (.rename j pairs) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan qeq parents typed check run
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  obtain ⟨_,pq,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,labels,check⟩ := ok_bind check
  obtain ⟨_,labels,_⟩ := ok_bind labels
  cases check
  simp only [evalPlan,lookup] at run; cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  have unique : ((prior j).ty.names.map (renamed pairs)).Nodup := by
    simpa [TableTy.names,Function.comp_def,renamed] using typed.1
  have names : (prior j).ty.names.map (renamed pairs) =
      (prior j).ty.fields.map (fun f => renamed pairs f.name) := by
    simp [TableTy.names,Function.comp_def]
  refine ⟨_,reindex_stream (prior_lt h) spec (zipIdx_nodup _) (fun _ hx => hx) (by simp) ?_⟩
  intro f hf _
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have inv := rename_inverse (labels_unique labels) (label_names labels) unique (List.mem_map_of_mem hg)
  have sps : samePlanStreams g.grain.origins
      (orderedOrigins (g.grain.origins.map fun o => {o with determinant := o.determinant.map (renamed pairs)})) :=
    ⟨fun o ho => ⟨_,mem_orderedOrigins.mpr (List.mem_map_of_mem ho),rfl,rfl⟩,
     fun o' ho' => by obtain ⟨o,ho,rfl⟩ := List.mem_map.mp (mem_orderedOrigins.mp ho'); exact ⟨o,ho,rfl,rfl⟩⟩
  refine ⟨g,hg,rfl,sps,?_ ,?_⟩
  · intro r hr
    have ltx : r.2 < (prior j).rows.length := by
      have := (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
      exact (List.getElem?_eq_some_iff.mp (by simpa using this)).1
    have gzx : (prior j).rows.zipIdx[r.2]? = some r := by
      rw [List.getElem?_eq_getElem (by simpa using ltx),List.getElem_zipIdx]
      have eqr : (prior j).rows[r.2]'ltx = r.1 :=
        Option.some.inj ((List.getElem?_eq_getElem ltx).symm.trans (by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2))
      cases r; simpa using eqr
    simp only [planDeps,atRow,gzx,Option.map_some,Option.getD_some]
    unfold renamed at inv
    rw [inv]
  · intro d fuel key origKey path
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨keep,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
      · cases hop
      · cases hop
      · simp only [recoveryParent] at hrec
        cases hrec
        unfold renamed at inv
        rw [inv] at path'
        refine ⟨fuel,key.map (fun x => (pairs.lookup x).getD x),path',?_⟩
        intro r hr x hx
        have ltx : r.2 < (prior j).rows.length := by
          have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
        have eqrx : x = r := zipIdx_eq_of_snd (List.mem_of_getElem? hx) hr (by
          rw [List.getElem?_eq_getElem (by simpa using ltx),List.getElem_zipIdx] at hx
          have := Option.some.inj hx; rw [← this]; simp)
        subst eqrx
        have keep' : key ⊆ (prior j).ty.names.map (renamed pairs) := by
          simpa [TableTy.names,qeq,Function.comp_def,renamed] using keep
        have eq := rename_project_eq (labels_unique labels) (label_names labels) unique
          (row_width (valid.keys.1.2 _ (indexed_mem hr))) keep'
        simp only [TableTy.names,List.map_map,Function.comp_def]
        unfold renamed at names eq
        rw [← names]
        exact eq

theorem pseudo_stream (j name secret version) : preservesStream (.pseudonymize j name secret version) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan _ parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,pq,eq,ty,lookup,valid⟩ := parents j _ (prior_found h).1
  rw [(prior_found h).2] at pq; cases pq
  obtain ⟨tags,_,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  simp only [evalPlan,(prior_found h).2,lookup,← ty] at run
  change (prior j).rows.mapM (fun r => ((prior j).ty.names.zip r).mapM (pseudonymCell macs name secret version)) = .ok ys at run
  obtain ⟨Sj,spec⟩ := valid.stream
  have namesEq : (((prior j).ty.fields.map (pseudoField name tags)).map Field.name) = (prior j).ty.names := by
    rw [List.map_map]; apply List.map_congr_left; intro f _; simp only [Function.comp_apply,pseudoField]; split <;> rfl
  refine ⟨_,reindex_stream (prior_lt (prior_found h).1) spec (zipIdx_nodup _) (fun _ hx => hx) (by simpa using mapped_size run) ?_⟩
  intro f hf _
  obtain ⟨f1,hf1,rfl⟩ := List.mem_map.mp hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf1
  rw [← ty] at hg
  have gname : (pseudoField name tags g).name = g.name := by unfold pseudoField; split <;> rfl
  have ggrain : (pseudoField name tags g).grain = g.grain := by unfold pseudoField; split <;> rfl
  refine ⟨g,hg,by rw [ggrain],by rw [ggrain]; exact retain_samePlanStreams _ g.grain,
    fun _ _ => by simp [planDeps,through,gname],?_⟩
  intro d fuel key origKey path
  cases fuel with
  | zero => simp [certifiedPath] at path
  | succ fuel =>
    obtain ⟨_,_,br⟩ := path_info plan path
    rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
    · cases hop
    · cases hop
    · simp only [recoveryParent] at hrec
      split at hrec <;> try contradiction
      rename_i safe; cases hrec
      simp at safe
      refine ⟨fuel,key,by simpa [gname] using path',?_⟩
      intro r hr x hx
      have ltx : r.2 < (prior j).rows.length := by
        have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
      have found : (prior j).rows[r.2]? = some x.1 := by
        rw [List.getElem?_eq_getElem (by simpa using ltx),List.getElem_zipIdx] at hx
        have := Option.some.inj hx; rw [← this]; exact List.getElem?_eq_getElem ltx
      have out : ys[r.2]? = some r.1 := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
      have hcell := mapped_index run _ _ _ found out
      apply project_eq_congr
      intro s hs
      have ne : s ≠ name := by rintro rfl; exact safe hs
      rw [retain_names,TableTy.names,← ty,namesEq]
      apply lookup_cells (row_width (valid.keys.1.2 _ (indexed_mem (List.mem_of_getElem? hx)))) hcell
      simp [pseudonymCell,ne]
      intro v w hw; cases hw; rfl

theorem window_stream (j ns os ws) : preservesStream (.window j ns os ws) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior _ plan _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  obtain ⟨_,pq,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  unfold windowType at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,pq,lookup,← ty] at run
  change windowRows (prior j).ty ns os ws (prior j).rows = .ok ys at run
  unfold windowRows at run
  obtain ⟨_,_,run⟩ := ok_bind run
  have unique := typed.1
  simp [TableTy.names,windowField,Function.comp_def] at unique
  obtain ⟨Sj,spec⟩ := valid.stream
  refine ⟨_,reindex_stream (prior_lt h) spec (zipIdx_nodup _) (fun _ hx => hx) (by simpa using mapped_size run) ?_⟩
  intro f hf nonadd
  rcases List.mem_append.mp hf with mem|mem
  · have absent : f.name ∉ ws.map Prod.fst := fun hm =>
      (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mem) _ hm rfl
    refine ⟨f,mem,rfl,⟨fun o ho => ⟨o,ho,rfl,rfl⟩,fun o ho => ⟨o,ho,rfl,rfl⟩⟩,
      fun _ _ => by simp [planDeps,no_named absent,through],?_⟩
    intro d fuel key origKey path
    cases fuel with
    | zero => simp [certifiedPath] at path
    | succ fuel =>
      obtain ⟨_,_,br⟩ := path_info plan path
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨j',m,k,hrec,_,path'⟩
      · cases hop
      · cases hop
      · cases hrec
        have keep : key ⊆ (prior j).ty.names := by
          cases fuel <;> try contradiction
          rw [ty]; exact (path_info pq path').1
        refine ⟨fuel,key,path',?_⟩
        intro r hr x hx
        have out : ys[r.2]? = some r.1 := by simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hr).2
        have hy := mapped_index run _ _ _ hx out
        obtain ⟨vs,_,hy⟩ := ok_bind hy
        have eqr : x.1 ++ vs = r.1 := Option.some.inj (by simpa [Pure.pure,Except.pure] using hy)
        rw [← eqr]
        apply project_eq_congr
        intro m hm
        simp only [TableTy.names,List.map_append]
        exact lookup_prefix (row_width (valid.keys.1.2 _ (indexed_mem (List.mem_of_getElem? hx)))) (keep hm) _ _
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp mem
    exact False.elim (nonadd rfl)

theorem suppression_stream (p i ctx inputs bags j q c tags coarser k person drop cols out ys prior)
    (checked : check p ctx = .ok ()) (planOp : p.plans[i]?.map Plan.op = some (.groups j k person (if drop then .drop else .mask)) ∨
      ∃ cs, p.plans[i]?.map Plan.op = some (.cells j k person cs))
    (parents : lineageParents p inputs i bags prior)
    (h : (p.plans.take i)[j]? = some q)
    (check : suppressionType p q c tags coarser k person drop cols = .ok out)
    (run : suppress p bags j k person drop cols = .ok ys) :
    ∃ S, streamSpec p inputs i ⟨out,ys,suppressedDeps p prior j k person drop⟩ S := by
  obtain ⟨ty,found⟩ := prior_found h
  obtain ⟨_,_,_,same,hx,valid⟩ := parents j _ ty
  unfold suppress at run; rw [found] at run; dsimp only at run
  split at run <;> try contradiction
  rename_i base ns aggs summary
  have lt : j < i := prior_lt ty
  obtain ⟨_,hb⟩ := summary_parent checked found summary i lt
  obtain ⟨_,pb,rfl,tb,xb,_⟩ := parents base _ hb
  obtain ⟨d,fields⟩ := suppression_fields _ _ _ _ _ _ _ _ _ _ _ _ _ summary check
  simp only [hx,pb,xb,Option.map_some,← tb,← same] at run
  obtain ⟨flags,computed,run⟩ := ok_bind run
  cases run
  obtain ⟨Sj,spec⟩ := valid.stream
  refine ⟨_,reindex_stream lt spec (selected_nodup (zipIdx_nodup _) (selected_sublist List.filter_sublist))
    (fun x mem => (List.mem_filter.mp mem).1) (mask_size _ _ _ _ _ _) ?_⟩
  intro f hf _
  rw [fields,← same] at hf
  obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hm
  refine ⟨x,mem,rfl,⟨fun o ho => ⟨o,ho,rfl,rfl⟩,fun o ho => ⟨o,ho,rfl,rfl⟩⟩,
    fun _ _ => by simp [suppressedDeps,found,summary,computed,through,suppressedField,maskIndices],?_⟩
  intro dom fuel key origKey path
  cases fuel with
  | zero => simp [certifiedPath] at path
  | succ fuel =>
    cases hpi : p.plans[i]? with
    | none => simp [certifiedPath,hpi] at path
    | some qi =>
      obtain ⟨_,_,br⟩ := path_info hpi path
      rw [hpi] at planOp
      rcases br with ⟨_,hop,_⟩|⟨_,_,hop,_⟩|⟨_,_,_,hrec,_⟩
      · rcases planOp with h1|⟨_,h2⟩
        · simp [hop] at h1
        · simp [hop] at h2
      · rcases planOp with h1|⟨_,h2⟩
        · simp [hop] at h1
        · simp [hop] at h2
      · rcases planOp with h1|⟨_,h2⟩
        · simp only [Option.map_some,Option.some.injEq] at h1
          rw [h1] at hrec; simp [recoveryParent] at hrec
        · simp only [Option.map_some,Option.some.injEq] at h2
          rw [h2] at hrec; simp [recoveryParent] at hrec

theorem groups_stream (j k person mode) : preservesStream (.groups j k person mode) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior checked plan _ parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  have hop : p.plans[i]?.map Plan.op = some (.groups j k person (if mode == .drop then .drop else .mask)) := by
    cases mode <;> simp [plan]
  exact suppression_stream _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked (.inl hop) parents h check run

theorem cells_stream (j k person cols) : preservesStream (.cells j k person cols) := by
  intro p i ctx t q_ty inputs bags perms macs ys prior checked plan _ parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  exact suppression_stream _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked (.inr ⟨cols,by simp [plan]⟩) parents h check run

end DanaCore
