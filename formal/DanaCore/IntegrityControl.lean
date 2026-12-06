import DanaCore.IntegrityControlAgg

namespace DanaCore

theorem evalPlan_err_iff {p : Program} {ctx : Context} {i : Nat} {q : Plan}
    {inputs₁ inputs₂ : Array (Rows × Rows)} {bags₁ bags₂ : Array Rows}
    {perms₁ perms₂ : List Permutation} {macs₁ macs₂ : List MacEntry}
    (hchk : check p (some ctx) = .ok ())
    (hq : p.plans[i]? = some q)
    (hct : planControlTrusted p q = true)
    (ht₁ : typedBags p bags₁) (ht₂ : typedBags p bags₂)
    (hsok₁ : summarizedOk p bags₁) (hsok₂ : summarizedOk p bags₂)
    (hsz₁ : inputs₁.size = p.sources.length) (hsz₂ : inputs₂.size = p.sources.length)
    (hbs₁ : bags₁.size = i) (hbs₂ : bags₂.size = i)
    (hprev : ∀ (j : Nat) (prev : Plan) (r₁ r₂ : Rows), j < i → p.plans[j]? = some prev →
      bags₁[j]? = some r₁ → bags₂[j]? = some r₂ → projTable trustLevel prev.ty r₁ r₂)
    (hperms : perms₁ = perms₂) (hmacs : macs₁ = macs₂)
    (hval_tr : planValTrace p q bags₁ = planValTrace p q bags₂) :
    ∀ code, evalPlan p i q inputs₁ bags₁ perms₁ macs₁ = .error code ↔
      evalPlan p i q inputs₂ bags₂ perms₂ macs₂ = .error code := by
  have hinf : inferPlan p i q.op (some ctx) = .ok q.ty :=
    (graph_checked hchk).2 (q,i) (List.mem_zipIdx_iff_getElem?.mpr hq)
  obtain ⟨raw,hraw,_,_,_,_,_⟩ := inferPlan_raw_fields hinf
  have bag_get : ∀ (j : Nat), j < i →
      ∃ r₁ r₂, bags₁[j]? = some r₁ ∧ bags₂[j]? = some r₂ := fun j hj =>
    ⟨bags₁[j]'(by omega),bags₂[j]'(by omega),Array.getElem?_eq_getElem (by omega),Array.getElem?_eq_getElem (by omega)⟩
  rcases q with ⟨qty,qop⟩
  dsimp only at hinf hraw hq hct hval_tr ⊢
  intro code
  cases qop with
  | read j arm =>
    unfold inferRaw at hraw; dsimp only at hraw
    cases hs : p.sources[j]? with
    | none => rw [hs] at hraw; cases hraw
    | some s =>
      have hj : j < p.sources.length := (List.getElem?_eq_some_iff.mp hs).1
      have hi₁ : inputs₁[j]? = some (inputs₁[j]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      have hi₂ : inputs₂[j]? = some (inputs₂[j]'(by omega)) := Array.getElem?_eq_getElem (by omega)
      unfold evalPlan; simp [hi₁,hi₂,pure,Except.pure]
  | select j _ | drop j _ | rename j _ | limit j _ | sort j _ | distinct j | dedupe j _ | longer j _ _ _ | redact j _ =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,_⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
    unfold evalPlan; simp [hpj,hb₁,hb₂,bind,Except.bind,pure,Except.pure]
  | union a b | join _ a b _ =>
    unfold inferRaw at hraw
    obtain ⟨ta,hta,hraw⟩ := ok_bind hraw; obtain ⟨tb,htb,_⟩ := ok_bind hraw
    obtain ⟨ha,pa,hpa,rfl⟩ := priorTy_some hta; obtain ⟨hb,pb,hpb,rfl⟩ := priorTy_some htb
    obtain ⟨ra₁,ra₂,hba₁,hba₂⟩ := bag_get a ha; obtain ⟨rb₁,rb₂,hbb₁,hbb₂⟩ := bag_get b hb
    unfold evalPlan; simp [hpa,hpb,hba₁,hba₂,hbb₁,hbb₂,bind,Except.bind,pure,Except.pure]
  | declassify j _ _ =>
    unfold inferRaw at hraw; unfold releaseType at hraw; simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
      unfold evalPlan; simp [hb₁,hb₂]
  | groups j k person mode =>
    unfold inferRaw at hraw; unfold releaseType at hraw; simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      rw [htk] at hraw; simp only [Option.getD_some] at hraw
      obtain ⟨_,_,hraw⟩ := ok_bind hraw
      unfold suppressionType at hraw
      cases hsop : prev.op with
      | summarize base ns aggs =>
        rw [hsop] at hraw
        have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
        have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
        have hinf_j : inferPlan p j prev.op (some ctx) = .ok prev.ty :=
          (graph_checked hchk).2 (prev,j) (List.mem_zipIdx_iff_getElem?.mpr hpj)
        obtain ⟨_,hraw_j,_,_,_,_,_⟩ := inferPlan_raw_fields hinf_j
        rw [hsop] at hraw_j; unfold inferRaw at hraw_j
        obtain ⟨_,htb,_⟩ := ok_bind hraw_j
        obtain ⟨hbj,basePlan,hbp,_⟩ := priorTy_some htb
        obtain ⟨s₁,s₂,hs₁,hs₂⟩ := bag_get j hj
        obtain ⟨b₁,b₂,hbb₁,hbb₂⟩ := bag_get base (Nat.lt_trans hbj hj)
        obtain ⟨fl₁,hfl₁⟩ := suppressionFlags_ok (t := basePlan.ty) (k := k) (person := person) (summary := s₁)
          (fun x hx a ha e harg => by
            simpa [hbp] using hsok₁ j prev base ns aggs b₁ hpj hsop (by simp [hs₁]) hbb₁ x hx a ha e harg)
        obtain ⟨fl₂,hfl₂⟩ := suppressionFlags_ok (t := basePlan.ty) (k := k) (person := person) (summary := s₂)
          (fun x hx a ha e harg => by
            simpa [hbp] using hsok₂ j prev base ns aggs b₂ hpj hsop (by simp [hs₂]) hbb₂ x hx a ha e harg)
        unfold evalPlan suppress
        simp only [hpj,hsop,hbp,Option.map_some,hs₁,hs₂,hbb₁,hbb₂,bind,Except.bind]
        rw [hfl₁,hfl₂]; simp [pure,Except.pure]
      | _ => rw [hsop] at hraw; cases hraw
  | cells j k person cols =>
    unfold inferRaw at hraw; unfold releaseType at hraw; simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      rw [htk] at hraw; simp only [Option.getD_some] at hraw
      obtain ⟨_,_,hraw⟩ := ok_bind hraw
      unfold suppressionType at hraw
      cases hsop : prev.op with
      | summarize base ns aggs =>
        rw [hsop] at hraw
        have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
        have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
        have hinf_j : inferPlan p j prev.op (some ctx) = .ok prev.ty :=
          (graph_checked hchk).2 (prev,j) (List.mem_zipIdx_iff_getElem?.mpr hpj)
        obtain ⟨_,hraw_j,_,_,_,_,_⟩ := inferPlan_raw_fields hinf_j
        rw [hsop] at hraw_j; unfold inferRaw at hraw_j
        obtain ⟨_,htb,_⟩ := ok_bind hraw_j
        obtain ⟨hbj,basePlan,hbp,_⟩ := priorTy_some htb
        obtain ⟨s₁,s₂,hs₁,hs₂⟩ := bag_get j hj
        obtain ⟨b₁,b₂,hbb₁,hbb₂⟩ := bag_get base (Nat.lt_trans hbj hj)
        obtain ⟨fl₁,hfl₁⟩ := suppressionFlags_ok (t := basePlan.ty) (k := k) (person := person) (summary := s₁)
          (fun x hx a ha e harg => by
            simpa [hbp] using hsok₁ j prev base ns aggs b₁ hpj hsop (by simp [hs₁]) hbb₁ x hx a ha e harg)
        obtain ⟨fl₂,hfl₂⟩ := suppressionFlags_ok (t := basePlan.ty) (k := k) (person := person) (summary := s₂)
          (fun x hx a ha e harg => by
            simpa [hbp] using hsok₂ j prev base ns aggs b₂ hpj hsop (by simp [hs₂]) hbb₂ x hx a ha e harg)
        unfold evalPlan suppress
        simp only [hpj,hsop,hbp,Option.map_some,hs₁,hs₂,hbb₁,hbb₂,bind,Except.bind]
        rw [hfl₁,hfl₂]; simp [pure,Except.pure]
      | _ => rw [hsop] at hraw; cases hraw
  | shuffle j =>
    unfold inferRaw at hraw; unfold releaseType at hraw; simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
      obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
      simp only [planControlTrusted,hpj,Option.map_some,Option.getD_some,beq_iff_eq] at hct
      obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hct
      have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ (by simp [trustLevel,hm])
      simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
      have hlen : r₁.length = r₂.length := by have := congrArg List.length hpr; simpa using this
      unfold evalPlan; simp only [hb₁,hb₂,hperms,bind,Except.bind]
      unfold shuffleRows; rw [hlen]
      cases perms₂.filter (fun (k,n,_) => k == i && n == r₂.length) with
      | nil => simp
      | cons hd tl =>
        cases tl with
        | cons _ _ => simp
        | nil =>
          rcases hd with ⟨_,_,perm⟩
          by_cases hok : perm.mergeSort == List.range r₂.length <;> simp [hok]
  | pseudonymize j n key version =>
    unfold inferRaw at hraw; unfold releaseType at hraw; simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
      obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
      simp only [planControlTrusted,hpj,Option.map_some,Option.getD_some,Bool.and_eq_true,beq_iff_eq] at hct
      obtain ⟨hax,hlk⟩ := hct
      cases hf : prev.ty.lookup n with
      | error _ => rw [hf] at hlk; cases hlk
      | ok f =>
        rw [hf] at hlk; simp only [beq_iff_eq] at hlk
        obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
        have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ (by simp [trustLevel,hm])
        simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
        have hlen : r₁.length = r₂.length := by have := congrArg List.length hpr; simpa using this
        have hfind : prev.ty.fields.find? (·.name == n) = some f := by
          unfold TableTy.lookup at hf
          cases hfd : prev.ty.fields.find? (·.name == n) <;> simp [hfd] at hf; subst hf; rfl
        have hfm : f ∈ prev.ty.fields := List.mem_of_find?_eq_some hfind
        have hfn : f.name = n := by simpa using List.find?_some hfind
        unfold evalPlan; simp only [hpj,hb₁,hb₂,hmacs,bind,Except.bind]
        apply list_mapM_err_iff hlen
        intro k hk1 hk2 c
        have htb₁ := typed_lookup ht₁ hpj hb₁; have htb₂ := typed_lookup ht₂ hpj hb₂
        have hpk : projRow trustLevel prev.ty.fields (r₁[k]'hk1) = projRow trustLevel prev.ty.fields (r₂[k]'hk2) := by
          have := congrArg (·[k]?) hpr; simp [hk1,hk2] at this; exact this
        have hlk_eq := zip_lookup_val htb₁.1 hfm hlk (htb₁.2 _ (List.getElem_mem hk1)).1
          (htb₂.2 _ (List.getElem_mem hk2)).1 hpk
        have hl1 : (prev.ty.names.zip (r₁[k]'hk1)).length = (prev.ty.names.zip (r₂[k]'hk2)).length := by
          simp [TableTy.names,(htb₁.2 _ (List.getElem_mem hk1)).1,(htb₂.2 _ (List.getElem_mem hk2)).1]
        apply list_mapM_err_iff hl1
        intro m hm1 hm2 c'
        simp only [List.length_zip,TableTy.names,List.length_map,(htb₁.2 _ (List.getElem_mem hk1)).1,
          (htb₂.2 _ (List.getElem_mem hk2)).1,Nat.min_self] at hm1 hm2
        simp only [List.getElem_zip,TableTy.names,List.getElem_map]
        by_cases hne : (prev.ty.fields[m]'hm1).name == n
        · have htr_m : (prev.ty.fields[m]'hm1).label.trust = .trusted := by
            have hnm : (prev.ty.fields[m]'hm1).name = f.name := (beq_iff_eq.mp hne).trans hfn.symm
            have hfm' := lookup_find_nodup htb₁.1 (List.getElem_mem hm1)
            rw [hnm,hfn] at hfm'
            rw [hfind] at hfm'
            exact (congrArg (fun x => x.label.trust) (Option.some.inj hfm')).symm.trans hlk
          have hveq : (r₁[k]'hk1)[m]'(by rw [(htb₁.2 _ (List.getElem_mem hk1)).1]; exact hm1) =
              (r₂[k]'hk2)[m]'(by rw [(htb₂.2 _ (List.getElem_mem hk2)).1]; exact hm2) := by
            have aux_ge : ∀ (fs : List Field) (a b : List Value) (idx : Nat)
                (hfi : idx < fs.length) (ha : a.length = fs.length) (hb : b.length = fs.length),
                projRow trustLevel fs a = projRow trustLevel fs b →
                (fs[idx]'hfi).label.trust = .trusted →
                a[idx]'(by omega) = b[idx]'(by omega) := by
              intro fs; induction fs with
              | nil => intro _ _ _ hfi; cases hfi
              | cons fld rest ihf =>
                intro a b idx hfi ha hb hp' ht'
                cases a with | nil => simp at ha | cons va as =>
                cases b with | nil => simp at hb | cons vb bs =>
                cases idx with
                | zero =>
                  simp only [List.getElem_cons_zero] at ht' ⊢
                  simp only [projRow,List.zip_cons_cons,List.filterMap_cons,trustLevel,ht',beq_self_eq_true,↓reduceIte,List.cons.injEq] at hp'
                  exact hp'.1
                | succ idx' =>
                  simp only [List.getElem_cons_succ] at ht' ⊢
                  simp only [projRow,List.zip_cons_cons,List.filterMap_cons] at hp'
                  cases hkf : trustLevel.keep fld.label with
                  | false => simp only [hkf,Bool.false_eq_true,↓reduceIte] at hp'; exact ihf as bs idx' (Nat.lt_of_succ_lt_succ hfi) (by simpa using ha) (by simpa using hb) hp' ht'
                  | true => simp only [hkf,↓reduceIte,List.cons.injEq] at hp'; exact ihf as bs idx' (Nat.lt_of_succ_lt_succ hfi) (by simpa using ha) (by simpa using hb) hp'.2 ht'
            exact aux_ge prev.ty.fields (r₁[k]'hk1) (r₂[k]'hk2) m hm1
              (htb₁.2 _ (List.getElem_mem hk1)).1 (htb₂.2 _ (List.getElem_mem hk2)).1 hpk htr_m
          rw [hveq]
        · have hbn : ((prev.ty.fields[m]'hm1).name != n) = true := by simp [bne,hne]
          simp [pseudonymCell,hbn,pure,Except.pure]
  | wider j n v cs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨nf,vf,_,hnlk,hvlk,_,_,_,_⟩ := widerType_facts hraw
    obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
    simp only [planControlTrusted,hpj,Option.map_some,Option.getD_some,Bool.and_eq_true,beq_iff_eq] at hct
    obtain ⟨⟨hax,hkept⟩,hnl_tr⟩ := hct
    have hnl : prev.ty.fields.find? (·.name == n) = some nf := by
      unfold TableTy.lookup at hnlk
      cases hfd : prev.ty.fields.find? (·.name == n) <;> simp [hfd] at hnlk; subst hnlk; rfl
    rw [hnlk] at hnl_tr; simp only [beq_iff_eq] at hnl_tr
    cases hkl : prev.ty.labels (prev.ty.names.filter fun x => x != n && x != v) with
    | error _ => simp [labelTrusted,hkl] at hkept
    | ok kl =>
      simp only [labelTrusted,hkl,beq_iff_eq] at hkept
      obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
      have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ (by simp [trustLevel,hm])
      simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
      have hv_eq := validatePivot_eq trustLevel (cols := cs) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
        hnl hkl (by simp [trustLevel,hnl_tr]) (by simp [trustLevel,hkept]) hpr []
      unfold evalPlan wider; simp only [hpj,hb₁,hb₂,hvlk,hv_eq,bind,Except.bind]
      cases validatePivot prev.ty n (prev.ty.names.filter fun x => x != n && x != v) cs r₂ [] <;> simp [pure,Except.pure]
  | «where» j e =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,hreq,hraw⟩ := ok_bind hraw; cases hraw
    have hv : validExpr prev.ty.fields e = true := by
      simp only [require] at hreq; split at hreq <;> try cases hreq
      rename_i hr; exact (Bool.and_eq_true _ _ |>.mp hr).1
    obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
    simp only [planControlTrusted,hpj,Option.map_some,Option.getD_some] at hct
    unfold evalPlan; simp only [hpj,hb₁,hb₂,bind,Except.bind]
    cases hc : (exprUnvalidatedFail e).1 with
    | false =>
      have hve := planValTrace_hasValErr (q := ⟨qty,.where j e⟩) rfl hpj hb₁ hb₂ hval_tr
      have hmid : (code = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) [e] r₁ = true) ↔
          (code = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) [e] r₂ = true) := by
        simpa [TableTy.names,opExprs] using congrArg (fun b => code = .validation ∧ b = true) hve
      exact (whereRows_valOnly_err (typed_lookup ht₁ hpj hb₁).2 hv hc code).trans
        (hmid.trans (whereRows_valOnly_err (typed_lookup ht₂ hpj hb₂).2 hv hc code).symm)
    | true =>
      simp only [hc,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hct
      obtain ⟨hax,htr_e⟩ := hct
      obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
      have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ (by simp [trustLevel,hm])
      simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
      have hotr := planValTrace_ordered_eq (q := ⟨qty,.where j e⟩) rfl hpj hb₁ hb₂ hax hval_tr
      have aux : ∀ (us vs : Rows),
          (∀ r ∈ us, aligned prev.ty.fields r) → (∀ r ∈ vs, aligned prev.ty.fields r) →
          us.map (projRow trustLevel prev.ty.fields) = vs.map (projRow trustLevel prev.ty.fields) →
          us.map (rowExprTrace prev.ty.names [e]) = vs.map (rowExprTrace prev.ty.names [e]) →
          ∀ c, whereRows prev.ty.names e us = .error c ↔ whereRows prev.ty.names e vs = .error c := by
        intro us; induction us with
        | nil => intro vs _ _ hp _ c; cases vs with | nil => simp [whereRows] | cons _ _ => simp at hp
        | cons u us ih =>
          intro vs hu hv' hp htr' c
          cases vs with
          | nil => simp at hp
          | cons v vs =>
            simp only [List.map_cons,List.cons.injEq] at hp htr'
            simp only [rowExprTrace,List.map_cons,List.map_nil,List.cons.injEq] at htr'
            have hhead := (expr_ni_trust (hu u List.mem_cons_self) (hv' v List.mem_cons_self)
              hp.1 hv htr'.1.1).2 htr_e
            have htl := ih vs (fun r hr => hu r (List.mem_cons_of_mem _ hr))
              (fun r hr => hv' r (List.mem_cons_of_mem _ hr)) hp.2 htr'.2
            unfold whereRows
            cases e1 : evalExpr (prev.ty.names.zip u) e with
            | error ec =>
              have e2 : evalExpr (prev.ty.names.zip v) e = .error ec := (hhead ec).mp e1
              rw [e2]
            | ok _ =>
              cases e2 : evalExpr (prev.ty.names.zip v) e with
              | error ec =>
                have e1' : evalExpr (prev.ty.names.zip u) e = .error ec := (hhead ec).mpr e2
                rw [e1] at e1'; cases e1'
              | ok _ =>
                cases w1 : whereRows prev.ty.names e us with
                | error ec => rw [(htl ec).mp w1]
                | ok _ =>
                  cases w2 : whereRows prev.ty.names e vs with
                  | error ec => have := (htl ec).mpr w2; rw [w1] at this; cases this
                  | ok _ => simp
      exact aux r₁ r₂ (typed_lookup ht₁ hpj hb₁).2 (typed_lookup ht₂ hpj hb₂).2 hpr hotr code
  | derive j xs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,_,_,_,_,hval,_⟩ := deriveType_facts hraw
    obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
    simp only [planControlTrusted,hpj,Option.map_some,Option.getD_some,List.all_eq_true] at hct
    unfold evalPlan; simp only [hpj,hb₁,hb₂]
    have hrew : ∀ (rows : Rows) (c : Code),
        (rows.mapM fun r => do
          let original := prev.ty.names.zip r
          let updates ← xs.mapM fun (p : NamedExpr) => do return (p.1,← evalExpr original p.2)
          return qty.names.filterMap (fun n => (updates ++ original).lookup n)) = .error c ↔
        rows.mapM (fun r => (xs.mapM (fun (x : NamedExpr) => match some x.2 with
          | none => Except.ok (x.1,Payload.bool true)
          | some e => (evalExpr (prev.ty.names.zip r) e).map (fun (v : Value) => (x.1,v.payload)))).map
          (fun _ => ([] : List Value))) = .error c := by
      intro rows c
      apply list_mapM_err_iff rfl
      intro k hk1 hk2 c'
      have hxs : ∀ (ps : List NamedExpr) (c'' : Code),
          (ps.mapM fun (p : NamedExpr) => do return (p.1,← evalExpr (prev.ty.names.zip (rows[k]'hk1)) p.2)) = .error c'' ↔
          ps.mapM (fun (x : NamedExpr) => (evalExpr (prev.ty.names.zip (rows[k]'hk1)) x.2).map fun (v : Value) => (x.1,v.payload)) = .error c'' := by
        intro ps
        induction ps with
        | nil => intro c''; simp [pure,Except.pure]
        | cons hd tl ihp =>
          intro c''
          rw [List.mapM_cons,List.mapM_cons]
          cases he : evalExpr (prev.ty.names.zip (rows[k]'hk1)) hd.2 with
          | error ec => simp [Except.map,bind,Except.bind]
          | ok _ =>
            cases ht1 : tl.mapM (fun (p : NamedExpr) => do return (p.1,← evalExpr (prev.ty.names.zip (rows[k]'hk1)) p.2)) with
            | error ec =>
              have ht2 := (ihp ec).mp ht1
              rw [ht2]; simp [Except.map,bind,Except.bind,pure,Except.pure]
            | ok _ =>
              cases ht2 : tl.mapM (fun (x : NamedExpr) => (evalExpr (prev.ty.names.zip (rows[k]'hk1)) x.2).map fun (v : Value) => (x.1,v.payload)) with
              | error ec => have := (ihp ec).mpr ht2; rw [ht1] at this; cases this
              | ok _ => simp [Except.map,bind,Except.bind,pure,Except.pure]
      dsimp only
      cases hm₁ : xs.mapM (fun (p : NamedExpr) => do return (p.1,← evalExpr (prev.ty.names.zip (rows[k]'hk1)) p.2)) with
      | error ec => rw [(hxs xs ec).mp hm₁]; simp [Except.map,bind,Except.bind]
      | ok _ =>
        cases hm₂ : xs.mapM (fun (x : NamedExpr) => (evalExpr (prev.ty.names.zip (rows[k]'hk1)) x.2).map fun (v : Value) => (x.1,v.payload)) with
        | error ec => have := (hxs xs ec).mpr hm₂; rw [hm₁] at this; cases this
        | ok _ => simp [Except.map,bind,Except.bind,pure,Except.pure]
    change (r₁.mapM fun r => do
        let original := prev.ty.names.zip r
        let updates ← xs.mapM fun (p : NamedExpr) => do return (p.1,← evalExpr original p.2)
        return qty.names.filterMap (fun n => (updates ++ original).lookup n)) = .error code ↔
      (r₂.mapM fun r => do
        let original := prev.ty.names.zip r
        let updates ← xs.mapM fun (p : NamedExpr) => do return (p.1,← evalExpr original p.2)
        return qty.names.filterMap (fun n => (updates ++ original).lookup n)) = .error code
    rw [hrew r₁ code,hrew r₂ code]
    by_cases hany : ∃ x ∈ xs, (exprUnvalidatedFail x.2).1 = true
    · obtain ⟨x0,hx0,hc0⟩ := hany
      have hax : prev.ty.axes.trust = .trusted := by
        have := hct x0 hx0; simp [hc0] at this; exact this.1
      obtain ⟨hm,ho⟩ := (trust_join_eq _ _).mp hax
      have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ (by simp [trustLevel,hm])
      simp only [trustLevel,ho,beq_self_eq_true,↓reduceIte] at hpr
      have hotr := planValTrace_ordered_eq (q := ⟨qty,.derive j xs⟩) rfl hpj hb₁ hb₂ hax hval_tr
      have hfm : xs.filterMap (fun x => some x.2) = opExprs (.derive j xs) := by
        simp [opExprs]
      rw [← hfm] at hotr
      exact mapM_rows_ordered_err_iff (mk := fun x p => (x.1,p)) (fin := fun _ _ => ([] : List Value))
        (typed_lookup ht₁ hpj hb₁).2 (typed_lookup ht₂ hpj hb₂).2 hpr
        (fun x hx e he => by
          cases he; refine ⟨hval x hx,?_⟩
          have := hct x hx; cases hcx : (exprUnvalidatedFail x.2).1 <;> simp_all)
        hotr code
    · have hall_f : ∀ x ∈ xs, (exprUnvalidatedFail x.2).1 = false := by
        intro x hx; cases hcx : (exprUnvalidatedFail x.2).1 with
        | false => rfl
        | true => exact absurd ⟨x,hx,hcx⟩ hany
      have hve := planValTrace_hasValErr (q := ⟨qty,.derive j xs⟩) rfl hpj hb₁ hb₂ hval_tr
      have hfm : xs.filterMap (fun x => some x.2) = opExprs (.derive j xs) := by
        simp [opExprs]
      have hmid : (code = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) (xs.filterMap fun x => some x.2) r₁ = true) ↔
          (code = .validation ∧ rowsHaveValErr (prev.ty.fields.map Field.name) (xs.filterMap fun x => some x.2) r₂ = true) := by
        simpa [TableTy.names,hfm] using congrArg (fun b => code = .validation ∧ b = true) hve
      exact (mapM_rows_valOnly_err (mk := fun x p => (x.1,p)) (fin := fun _ _ => ([] : List Value))
          (typed_lookup ht₁ hpj hb₁).2 (fun x hx e he => by cases he; exact ⟨hval x hx,hall_f x hx⟩) code).trans
        (hmid.trans (mapM_rows_valOnly_err (mk := fun x p => (x.1,p)) (fin := fun _ _ => ([] : List Value))
          (typed_lookup ht₂ hpj hb₂).2 (fun x hx e he => by cases he; exact ⟨hval x hx,hall_f x hx⟩) code).symm)
  | summarize j ns aggs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,_,_,_,_,_,_,hva⟩ := valid_summary_aggs hraw
    obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
    simp only [planControlTrusted,hpj,Option.map_some,Option.getD_some,List.all_eq_true] at hct
    unfold evalPlan; simp only [hpj,hb₁,hb₂,bind,Except.bind]
    exact summarize_err_iff hpj hb₁ hb₂ (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hva hct (hprev j prev r₁ r₂ hj hpj hb₁ hb₂) hval_tr code
  | window j ns os ws =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,_,_,_,_,_,hvw⟩ := valid_window_wins hraw
    obtain ⟨r₁,r₂,hb₁,hb₂⟩ := bag_get j hj
    simp only [planControlTrusted,hpj,Option.map_some,Option.getD_some,List.all_eq_true] at hct
    unfold evalPlan; simp only [hpj,hb₁,hb₂,bind,Except.bind]
    exact window_err_iff hpj hb₁ hb₂ (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hvw hct (hprev j prev r₁ r₂ hj hpj hb₁ hb₂) hval_tr code

theorem evalPlan_control_step {p : Program} {ctx : Context} {i : Nat} {q : Plan}
    {inputs₁ inputs₂ : Array (Rows × Rows)} {bags₁ bags₂ : Array Rows}
    {perms₁ perms₂ : List Permutation} {macs₁ macs₂ : List MacEntry}
    (hchk : check p (some ctx) = .ok ())
    (hq : p.plans[i]? = some q)
    (hct : planControlTrusted p q = true)
    (ht₁ : typedBags p bags₁) (ht₂ : typedBags p bags₂)
    (hsok₁ : summarizedOk p bags₁) (hsok₂ : summarizedOk p bags₂)
    (hsz₁ : inputs₁.size = p.sources.length) (hsz₂ : inputs₂.size = p.sources.length)
    (hbs₁ : bags₁.size = i) (hbs₂ : bags₂.size = i)
    (hins : ∀ (j : Nat) (s : Source) (p₁ p₂ : Rows × Rows), p.sources[j]? = some s →
      inputs₁[j]? = some p₁ → inputs₂[j]? = some p₂ →
      projTable trustLevel s.ty.accepted p₁.1 p₂.1 ∧
      (∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy p₁.2 p₂.2))
    (hprev : ∀ (j : Nat) (prev : Plan) (r₁ r₂ : Rows), j < i → p.plans[j]? = some prev →
      bags₁[j]? = some r₁ → bags₂[j]? = some r₂ → projTable trustLevel prev.ty r₁ r₂)
    (hperms : perms₁ = perms₂) (hmacs : macs₁ = macs₂)
    (hval_tr : planValTrace p q bags₁ = planValTrace p q bags₂) :
    (∃ e, evalPlan p i q inputs₁ bags₁ perms₁ macs₁ = .error e ∧
      evalPlan p i q inputs₂ bags₂ perms₂ macs₂ = .error e) ∨
    (∃ out₁ out₂, evalPlan p i q inputs₁ bags₁ perms₁ macs₁ = .ok out₁ ∧
      evalPlan p i q inputs₂ bags₂ perms₂ macs₂ = .ok out₂ ∧
      projTable trustLevel q.ty out₁ out₂) := by
  have heq := evalPlan_err_iff hchk hq hct ht₁ ht₂ hsok₁ hsok₂ hsz₁ hsz₂ hbs₁ hbs₂ hprev hperms hmacs hval_tr
  cases e1 : evalPlan p i q inputs₁ bags₁ perms₁ macs₁ with
  | error c => exact Or.inl ⟨c,rfl,(heq c).mp e1⟩
  | ok out₁ =>
    cases e2 : evalPlan p i q inputs₂ bags₂ perms₂ macs₂ with
    | error c => have := (heq c).mpr e2; rw [e1] at this; cases this
    | ok out₂ =>
      exact Or.inr ⟨out₁,out₂,rfl,rfl,
        evalPlan_trust_step hchk hq ht₁ ht₂ hins hprev hperms hmacs hval_tr e1 e2⟩

end DanaCore
