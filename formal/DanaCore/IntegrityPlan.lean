import DanaCore.IntegrityPlanHelpers

namespace DanaCore

private theorem zip_map_left {α β : Type} (xs : List α) (f : α → β) :
    ∀ pair ∈ (xs.map f).zip xs, ∃ x ∈ xs, pair = (f x,x) := by
  induction xs with
  | nil => intro _ hc; cases hc
  | cons x xs ih =>
    intro pair hp; simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at hp
    rcases hp with rfl|htl
    · exact ⟨x,List.mem_cons_self,rfl⟩
    · obtain ⟨y,hy,heq⟩ := ih pair htl; exact ⟨y,List.mem_cons_of_mem _ hy,heq⟩

private theorem trust_of_congr {t₁ t₂ : TableTy} {a b : Rows}
    (hm : t₁.membership = t₂.membership) (ho : t₁.order = t₂.order)
    (hl : t₁.fields.length = t₂.fields.length)
    (hlab : ∀ pair ∈ t₁.fields.zip t₂.fields, trustLevel.keep pair.1.label = trustLevel.keep pair.2.label)
    (h : projTable trustLevel t₂ a b) : projTable trustLevel t₁ a b :=
  projTable_rename trustLevel hm ho hl hlab h

theorem evalPlan_trust_step {p : Program} {ctx : Context} {i : Nat} {q : Plan}
    {inputs₁ inputs₂ : Array (Rows × Rows)} {bags₁ bags₂ : Array Rows}
    {perms₁ perms₂ : List Permutation} {macs₁ macs₂ : List MacEntry} {out₁ out₂ : Rows}
    (hchk : check p (some ctx) = .ok ())
    (hq : p.plans[i]? = some q)
    (ht₁ : typedBags p bags₁) (ht₂ : typedBags p bags₂)
    (hins : ∀ (j : Nat) (s : Source) (p₁ p₂ : Rows × Rows), p.sources[j]? = some s →
      inputs₁[j]? = some p₁ → inputs₂[j]? = some p₂ →
      projTable trustLevel s.ty.accepted p₁.1 p₂.1 ∧
      (∀ badTy, s.ty.quarantine = some badTy → projTable trustLevel badTy p₁.2 p₂.2))
    (hprev : ∀ (j : Nat) (prev : Plan) (r₁ r₂ : Rows), j < i → p.plans[j]? = some prev →
      bags₁[j]? = some r₁ → bags₂[j]? = some r₂ → projTable trustLevel prev.ty r₁ r₂)
    (hperms : perms₁ = perms₂) (hmacs : macs₁ = macs₂)
    (hval_tr : planValTrace p q bags₁ = planValTrace p q bags₂)
    (ev₁ : evalPlan p i q inputs₁ bags₁ perms₁ macs₁ = .ok out₁)
    (ev₂ : evalPlan p i q inputs₂ bags₂ perms₂ macs₂ = .ok out₂) :
    projTable trustLevel q.ty out₁ out₂ := by
  have hinf : inferPlan p i q.op (some ctx) = .ok q.ty :=
    (graph_checked hchk).2 (q,i) (List.mem_zipIdx_iff_getElem?.mpr hq)
  obtain ⟨raw,hraw,hfs,hm,ho,_,_⟩ := inferPlan_raw_fields hinf
  rcases q with ⟨qty,qop⟩
  dsimp only at hinf hraw hfs hm ho hq hval_tr ev₁ ev₂ ⊢
  cases qop with
  | read j arm =>
    unfold inferRaw at hraw; dsimp only at hraw
    cases hs : p.sources[j]? with
    | none => rw [hs] at hraw; cases hraw
    | some s =>
      rw [hs] at hraw; dsimp only at hraw
      unfold evalPlan at ev₁ ev₂; dsimp only at ev₁ ev₂
      cases hi₁ : inputs₁[j]? with
      | none => rw [hi₁] at ev₁; cases ev₁
      | some p₁ =>
        rw [hi₁] at ev₁
        cases hi₂ : inputs₂[j]? with
        | none => rw [hi₂] at ev₂; cases ev₂
        | some p₂ =>
          rw [hi₂] at ev₂
          injection ev₁ with e₁; injection ev₂ with e₂; subst e₁; subst e₂
          obtain ⟨hacc,hbad⟩ := hins j s p₁ p₂ hs hi₁ hi₂
          cases arm with
          | ok =>
            simp only [beq_self_eq_true,↓reduceIte] at hraw ⊢
            injection hraw with hr; subst hr
            exact trust_of_congr hm ho (by rw [hfs]) (by rw [hfs]; exact zip_self_label_eq _) hacc
          | bad =>
            simp only [beq_iff_eq,reduceCtorEq,↓reduceIte] at hraw ⊢
            cases hqt : s.ty.quarantine with
            | none => rw [hqt] at hraw; cases hraw
            | some badTy =>
              rw [hqt] at hraw; injection hraw with hr; subst hr
              exact trust_of_congr hm ho (by rw [hfs]) (by rw [hfs]; exact zip_self_label_eq _) (hbad badTy hqt)
  | select j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,hraw⟩ := ok_bind hraw
    obtain ⟨_,_,hraw⟩ := ok_bind hraw
    obtain ⟨fs,hfls,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    let mid : TableTy := {prev.ty with fields := fs}
    have hnames : qty.names = mid.names := by unfold TableTy.names; rw [hfs]; exact retain_names mid ns
    rw [hnames]
    have hmid := projTable_select_drop trustLevel (out := mid) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      rfl rfl (mapM_lookup_fields hfls) (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
    exact trust_of_congr (by simpa [retain] using hm) (by simpa [retain] using ho)
      (by rw [hfs]; exact retain_fields_len mid ns) (by rw [hfs]; exact retain_fields_label_eq trustLevel mid ns) hmid
  | drop j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,hraw⟩ := ok_bind hraw; obtain ⟨_,_,hraw⟩ := ok_bind hraw; cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    have htb₁ := typed_lookup ht₁ hpj hb₁
    let fs := prev.ty.fields.filter fun f => !ns.contains f.name
    let mid : TableTy := {prev.ty with fields := fs}
    have hnames : qty.names = mid.names := by unfold TableTy.names; rw [hfs]; exact retain_names mid (fs.map Field.name)
    rw [hnames]
    have hsub : ∀ f ∈ mid.fields, prev.ty.fields.find? (·.name == f.name) = some f := fun f hf =>
      lookup_find_nodup htb₁.1 (List.mem_filter.mp hf).1
    have hmid := projTable_select_drop trustLevel (out := mid) htb₁ (typed_lookup ht₂ hpj hb₂)
      rfl rfl hsub (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
    exact trust_of_congr (by simpa [retain] using hm) (by simpa [retain] using ho)
      (by rw [hfs]; exact retain_fields_len mid _) (by rw [hfs]; exact retain_fields_label_eq trustLevel mid _) hmid
  | rename j pairs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,hraw⟩ := ok_bind hraw; obtain ⟨_,_,hraw⟩ := ok_bind hraw; cases hraw
    unfold evalPlan at ev₁ ev₂; dsimp only at ev₁ ev₂
    cases hb₁ : bags₁[j]? with
    | none => rw [hb₁] at ev₁; cases ev₁
    | some r₁ =>
      rw [hb₁] at ev₁; cases ev₁
      cases hb₂ : bags₂[j]? with
      | none => rw [hb₂] at ev₂; cases ev₂
      | some r₂ =>
        rw [hb₂] at ev₂; cases ev₂
        exact trust_of_congr (t₂ := prev.ty) hm ho (by rw [hfs]; simp)
          (by rw [hfs]; intro pair hp; obtain ⟨f,_,heq⟩ := zip_map_left prev.ty.fields _ pair hp; subst heq; rfl)
          (hprev j prev out₁ out₂ hj hpj hb₁ hb₂)
  | redact j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,hraw⟩ := ok_bind hraw; obtain ⟨_,_,hraw⟩ := ok_bind hraw; cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    let rfs := prev.ty.fields.map fun f => if ns.contains f.name then
      Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,tableOrigins prev.ty (readAncestors p i j) i⟩ .raw else f
    let mid : TableTy := {prev.ty with fields := rfs}
    have hrl : mid.fields.length = prev.ty.fields.length := by simp [mid,rfs]
    have hrlab : ∀ k (hk : k < prev.ty.fields.length),
        trustLevel.keep (mid.fields[k]'(by omega)).label =
          if ns.contains (prev.ty.fields[k]'hk).name then true else trustLevel.keep (prev.ty.fields[k]'hk).label := by
      intro k hk
      simp only [mid,rfs,List.getElem_map]
      cases hnc : ns.contains (prev.ty.fields[k]'hk).name <;> simp [trustLevel,bottom]
    have hmid := projTable_redact trustLevel (out := mid) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      rfl rfl hrl hrlab (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
    exact trust_of_congr (by simpa [retain] using hm) (by simpa [retain] using ho)
      (by rw [hfs]; exact retain_fields_len mid _) (by rw [hfs]; exact retain_fields_label_eq trustLevel mid _) hmid
  | limit j n =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht; cases hraw
    unfold evalPlan at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_limit trustLevel hm ho hfs (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | sort j os =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,hraw⟩ := ok_bind hraw; obtain ⟨ol,hol,hraw⟩ := ok_bind hraw; cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_sort trustLevel (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hm ho hfs hol (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | distinct j =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,hraw⟩ := ok_bind hraw; obtain ⟨kl,hkl,hraw⟩ := ok_bind hraw; cases hraw
    unfold evalPlan at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    have hnd : (Op.distinct j != Op.distinct j) = false := by change (!(j == j)) = false; simp
    have hfs' : qty.fields = prev.ty.fields := by rw [hfs]; simp [hnd]
    exact projTable_distinct trustLevel (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hm ho hfs' hkl (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | dedupe j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,_,hraw⟩ := ok_bind hraw; obtain ⟨kl,hkl,hraw⟩ := ok_bind hraw; cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_dedupe trustLevel (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hm ho (by rw [hfs]; simp)
      (by rw [hfs]; intro pair hp; obtain ⟨f,_,heq⟩ := zip_map_left prev.ty.fields _ pair hp; subst heq; dsimp only; split <;> rfl)
      hkl (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | union a b =>
    unfold inferRaw at hraw
    obtain ⟨ta,hta,hraw⟩ := ok_bind hraw; obtain ⟨tb,htb,hraw⟩ := ok_bind hraw
    obtain ⟨ha,pa,hpa,rfl⟩ := priorTy_some hta; obtain ⟨hb,pb,hpb,rfl⟩ := priorTy_some htb
    obtain ⟨_,hnames,hraw⟩ := ok_bind hraw; obtain ⟨ufs,hufs,hraw⟩ := ok_bind hraw; cases hraw
    unfold evalPlan at ev₁ ev₂
    obtain ⟨ra₁,hba₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨rb₁,hbb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨ra₂,hba₂,ev₂⟩ := eval_bags_lookup ev₂; obtain ⟨rb₂,hbb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    have hneq : pa.ty.fields.length = pb.ty.fields.length := by
      simp only [require,beq_iff_eq] at hnames
      split at hnames <;> try cases hnames
      rename_i hne; have := congrArg List.length hne; simpa [TableTy.names] using this
    have hulen : qty.fields.length = pa.ty.fields.length := by
      rw [hfs,canonicalizeFields_length,mapM_length hufs,List.length_zip,hneq,Nat.min_self]
    have hulab : ∀ k (hk : k < pa.ty.fields.length),
        (qty.fields[k]'(by omega)).label = (pa.ty.fields[k]'hk).label.join (pb.ty.fields[k]'(by omega)).label := by
      intro k hk
      have hstep := mapM_getElem hufs (k := k) (by simp [hneq]; omega)
      unfold unionField at hstep; simp only [List.getElem_zip] at hstep
      obtain ⟨_,hreq,hstep⟩ := ok_bind hstep; injection hstep with hfk
      have hqeq : (qty.fields[k]'(by omega)).label = (ufs[k]'(by rw [mapM_length hufs]; simp [hneq]; omega)).label := by
        simp [hfs,canonicalizeFields,canonicalizeField]
      rw [hqeq,← hfk]
    have hw₁ : ∀ pair ∈ pa.ty.fields.zip qty.fields, trustLevel.keep pair.2.label = true → trustLevel.keep pair.1.label = true := by
      intro pair hp h2
      obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hp
      simp only [List.length_zip] at hk; simp only [List.getElem_zip] at heq
      rw [← heq] at h2 ⊢
      have hk' : k < pa.ty.fields.length := by omega
      rw [hulab k hk',trustLevel.keep_join_iff] at h2; exact h2.1
    have hw₂ : ∀ pair ∈ pb.ty.fields.zip qty.fields, trustLevel.keep pair.2.label = true → trustLevel.keep pair.1.label = true := by
      intro pair hp h2
      obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hp
      simp only [List.length_zip] at hk; simp only [List.getElem_zip] at heq
      rw [← heq] at h2 ⊢
      have hk' : k < pa.ty.fields.length := by omega
      rw [hulab k hk',trustLevel.keep_join_iff] at h2; exact h2.2
    exact projTable_union trustLevel (typed_lookup ht₁ hpa hba₁) (typed_lookup ht₂ hpa hba₂)
      (typed_lookup ht₁ hpb hbb₁) (typed_lookup ht₂ hpb hbb₂) hm ho hulen.symm (by omega) hw₁ hw₂
      (hprev a pa ra₁ ra₂ ha hpa hba₁ hba₂) (hprev b pb rb₁ rb₂ hb hpb hbb₁ hbb₂)
  | longer j cs n v =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨first,cl,g,hcl,hlm,hlo,hll,hllab⟩ := longerType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_longer trustLevel (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      (hm.trans hlm) (ho.trans hlo) (tableOrigins prev.ty (readAncestors p i j) i) n v first cl g hcl (by rw [hfs]; exact hll)
      (by rw [hfs]; exact hllab trustLevel) (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | join kind a b ns =>
    unfold inferRaw at hraw
    obtain ⟨ta,hta,hraw⟩ := ok_bind hraw; obtain ⟨tb,htb,hraw⟩ := ok_bind hraw
    obtain ⟨ha,pa,hpa,rfl⟩ := priorTy_some hta; obtain ⟨hb,pb,hpb,rfl⟩ := priorTy_some htb
    obtain ⟨la,lb,hla,hlb,hjm,hjo,hjf⟩ := joinType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpa,hpb] at ev₁ ev₂
    obtain ⟨ra₁,ha₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨rb₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨ra₂,ha₂,ev₂⟩ := eval_bags_lookup ev₂; obtain ⟨rb₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_join trustLevel (typed_lookup ht₁ hpa ha₁) (typed_lookup ht₂ hpa ha₂)
      (typed_lookup ht₁ hpb hb₁) (typed_lookup ht₂ hpb hb₂)
      (hm.trans hjm) (ho.trans hjo) (hfs.trans hjf) hla hlb
      (hprev a pa ra₁ ra₂ ha hpa ha₁ ha₂) (hprev b pb rb₁ rb₂ hb hpb hb₁ hb₂)
  | wider j n v cs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨nf,vf,kl,hnf,hvf,hkl,hwm,hwo,hwlen,hwlab⟩ := widerType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    exact projTable_wider trustLevel (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂) hnf hvf hkl
      (hm.trans hwm) (ho.trans hwo) (by rw [hfs]; exact hwlen) (by rw [hfs]; exact hwlab trustLevel)
      (hprev j prev r₁ r₂ hj hpj hb₁ hb₂) ev₁ ev₂
  | «where» j e =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,hreq,hraw⟩ := ok_bind hraw; cases hraw
    have hv : validExpr prev.ty.fields e = true := by
      unfold require at hreq; split at hreq <;> try cases hreq
      rename_i hc; exact (Bool.and_eq_true _ _ |>.mp hc).1
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    intro hmq
    rw [hm,trustLevel.keep_join_iff] at hmq
    obtain ⟨hmp,hme⟩ := hmq
    have hmt : prev.ty.membership.trust = .trusted := by simpa [trustLevel] using hmp
    have het : e.label.trust = .trusted := by simpa [trustLevel] using hme
    have hprev' := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hmp
    unfold planValTrace at hval_tr
    have hne_u : (prev.ty.membership.trust == .untrusted) = false := by simp [hmt]
    simp only [opExprParent,opExprs,hpj,hb₁,hb₂,hne_u,Bool.false_eq_true,↓reduceIte] at hval_tr
    rw [ho,hfs]
    cases hord : prev.ty.order.trust with
    | trusted =>
      have hko : trustLevel.keep ((prev.ty.membership.join e.label).join prev.ty.order) = true := by
        simp [trustLevel,Label.join,hmt,het,hord]
      have hkop : trustLevel.keep prev.ty.order = true := by simp [trustLevel,hord]
      simp only [hko,↓reduceIte]
      simp only [hkop,↓reduceIte] at hprev'
      simp only [hord,beq_self_eq_true,↓reduceIte,PlanValTrace.ordered.injEq] at hval_tr
      have hfilt : ∀ (as bs o₁ o₂ : Rows),
          (∀ r ∈ as, aligned prev.ty.fields r) → (∀ r ∈ bs, aligned prev.ty.fields r) →
          as.map (projRow trustLevel prev.ty.fields) = bs.map (projRow trustLevel prev.ty.fields) →
          as.map (rowExprTrace prev.ty.names [e]) = bs.map (rowExprTrace prev.ty.names [e]) →
          whereRows prev.ty.names e as = .ok o₁ → whereRows prev.ty.names e bs = .ok o₂ →
          o₁.map (projRow trustLevel prev.ty.fields) = o₂.map (projRow trustLevel prev.ty.fields) := by
        intro as
        induction as with
        | nil =>
          intro bs o₁ o₂ _ _ hp _ f1 f2
          cases bs with
          | nil => unfold whereRows at f1 f2; cases f1; cases f2; rfl
          | cons _ _ => simp at hp
        | cons u us ih =>
          intro bs o₁ o₂ hu hva hp htr f1 f2
          cases bs with
          | nil => simp at hp
          | cons v vs =>
            simp only [List.map_cons,List.cons.injEq] at hp htr
            unfold whereRows at f1 f2
            cases e1 : evalExpr (prev.ty.names.zip u) e with
            | error _ => rw [e1] at f1; cases f1
            | ok v₁ =>
              rw [e1] at f1
              cases e2 : evalExpr (prev.ty.names.zip v) e with
              | error _ => rw [e2] at f2; cases f2
              | ok v₂ =>
                rw [e2] at f2
                simp only [rowExprTrace,List.map_cons,List.map_nil,List.cons.injEq] at htr
                have hveq := (expr_ni_trust (hu u List.mem_cons_self) (hva v List.mem_cons_self)
                  hp.1 hv htr.1.1).1 het v₁ v₂ e1 e2
                subst hveq
                cases hr1 : whereRows prev.ty.names e us with
                | error _ => rw [hr1] at f1; cases f1
                | ok rs₁ =>
                  rw [hr1] at f1; cases f1
                  cases hr2 : whereRows prev.ty.names e vs with
                  | error _ => rw [hr2] at f2; cases f2
                  | ok rs₂ =>
                    rw [hr2] at f2; cases f2
                    have ihr := ih vs rs₁ rs₂ (fun r hr => hu r (List.mem_cons_of_mem _ hr))
                      (fun r hr => hva r (List.mem_cons_of_mem _ hr)) hp.2 htr.2 hr1 hr2
                    cases v₁.payload == .bool true <;> simp [hp.1,ihr]
      exact hfilt r₁ r₂ out₁ out₂ (typed_lookup ht₁ hpj hb₁).2 (typed_lookup ht₂ hpj hb₂).2 hprev' hval_tr ev₁ ev₂
    | untrusted =>
      have hko : trustLevel.keep ((prev.ty.membership.join e.label).join prev.ty.order) = false := by
        simp [trustLevel,Label.join,hord]
      have hne_o : (prev.ty.order.trust == .trusted) = false := by simp [hord]
      simp only [hko,Bool.false_eq_true,↓reduceIte]
      simp only [hne_o,Bool.false_eq_true,↓reduceIte,PlanValTrace.unordered.injEq] at hval_tr
      exact whereRows_trust_perm (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
        hv het (perm_of_quot_eq hval_tr) ev₁ ev₂
  | derive j xs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨rfs,hdm,hdo,hdlen,hdnames,hdlab,hval,hdf⟩ := deriveType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    let mid : TableTy := {qty with fields := rfs}
    have hqnames : qty.names = mid.names := by unfold TableTy.names; rw [hfs]; exact hdnames
    rw [hqnames] at ev₁ ev₂
    have hmid : projTable trustLevel mid out₁ out₂ := by
      intro hmq
      have hmp : trustLevel.keep prev.ty.membership = true := by simpa [mid,hm,hdm] using hmq
      have hmt : prev.ty.membership.trust = .trusted := by simpa [trustLevel] using hmp
      have hprev' := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hmp
      unfold planValTrace at hval_tr
      have hne_u : (prev.ty.membership.trust == .untrusted) = false := by simp [hmt]
      simp only [opExprParent,opExprs,hpj,hb₁,hb₂,hne_u,Bool.false_eq_true,↓reduceIte] at hval_tr
      change if qty.order.trust == .trusted then _ else _
      rw [ho,hdo]
      cases hord : prev.ty.order.trust with
      | trusted =>
        have hko : trustLevel.keep prev.ty.order = true := by simp [trustLevel,hord]
        simp only [beq_self_eq_true,↓reduceIte]
        simp only [hko,↓reduceIte] at hprev'
        simp only [hord,beq_self_eq_true,↓reduceIte,PlanValTrace.ordered.injEq] at hval_tr
        exact derive_ordered_eq trustLevel (out := mid) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
          hprev' hdf
          (fun k hk1 hk2 n e hlk hke v₁ v₂ he₁ he₂ => by
            have hmem : (n,e) ∈ xs := by
              have aux_lk : ∀ (ps : List NamedExpr), ps.lookup n = some e → (n,e) ∈ ps := by
                intro ps; induction ps with
                | nil => intro h; simp at h
                | cons hd tl ihl =>
                  intro h; unfold List.lookup at h
                  cases hbn : (n == hd.1) with
                  | true =>
                    rw [hbn] at h; injection h with he; subst he
                    have hne := beq_iff_eq.mp hbn; rcases hd with ⟨k,v⟩; simp only at hne; subst hne; exact List.mem_cons_self
                  | false => rw [hbn] at h; exact List.mem_cons_of_mem _ (ihl h)
              exact aux_lk xs hlk
            obtain ⟨idx,hidx,hget⟩ := List.mem_iff_getElem.mp hmem
            have hrow_tr : rowExprTrace prev.ty.names (xs.map Prod.snd) (r₁[k]'hk1) =
                rowExprTrace prev.ty.names (xs.map Prod.snd) (r₂[k]'hk2) := by
              have := congrArg (·[k]?) hval_tr; simp [hk1,hk2] at this; exact this
            have htr_e : exprValidations [] (prev.ty.names.zip (r₁[k]'hk1)) e =
                exprValidations [] (prev.ty.names.zip (r₂[k]'hk2)) e := by
              have := congrArg (·[idx]?) hrow_tr
              simp only [rowExprTrace,List.getElem?_map,List.getElem?_eq_getElem hidx,hget,Option.map_some] at this
              exact Option.some.inj this
            have hpr_k : projRow trustLevel prev.ty.fields (r₁[k]'hk1) = projRow trustLevel prev.ty.fields (r₂[k]'hk2) := by
              have := congrArg (·[k]?) hprev'; simp [hk1,hk2] at this; exact this
            exact (expr_ni_trust ((typed_lookup ht₁ hpj hb₁).2 _ (List.getElem_mem hk1))
              ((typed_lookup ht₂ hpj hb₂).2 _ (List.getElem_mem hk2)) hpr_k (hval (n,e) hmem) htr_e).1
              (by simpa [trustLevel] using hke) v₁ v₂ he₁ he₂)
          ev₁ ev₂
      | untrusted =>
        have hne_o : (prev.ty.order.trust == .trusted) = false := by simp [hord]
        simp only [hne_o,Bool.false_eq_true,↓reduceIte,PlanValTrace.unordered.injEq] at hval_tr
        simp only [beq_iff_eq,reduceCtorEq,↓reduceIte]
        exact derive_trust_perm (out := mid) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
          hval hdf (perm_of_quot_eq hval_tr) ev₁ ev₂
    exact trust_of_congr (t₂ := mid) rfl rfl (by rw [hfs]; exact hdlen) (by rw [hfs]; exact hdlab trustLevel) hmid
  | summarize j ns aggs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨kl,keys,hkl,hkeys,hsm,hso,hslen,hslab,hva⟩ := valid_summary_aggs hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    exact projTable_summarize trustLevel (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hkl hkeys (hm.trans hsm) (ho.trans hso) (by rw [hfs]; exact hslen) (by rw [hfs]; exact hslab trustLevel)
      (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
      (fun hax k hk1 hk2 x hx e harg hke v₁ v₂ he₁ he₂ => by
        simp only [TableTy.axes,trustLevel.keep_join_iff] at hax
        have hmt : prev.ty.membership.trust = .trusted := by simpa [trustLevel] using hax.1.1
        have hot : prev.ty.order.trust = .trusted := by simpa [trustLevel] using hax.1.2
        have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hax.1.1
        simp only [hax.1.2,↓reduceIte] at hpr
        have hpr_k : projRow trustLevel prev.ty.fields (r₁[k]'hk1) = projRow trustLevel prev.ty.fields (r₂[k]'hk2) := by
          have := congrArg (·[k]?) hpr; simp [hk1,hk2] at this; exact this
        unfold planValTrace at hval_tr
        have hne_u : (prev.ty.membership.trust == .untrusted) = false := by simp [hmt]
        simp only [opExprParent,opExprs,hpj,hb₁,hb₂,hne_u,hot,Bool.false_eq_true,
          beq_self_eq_true,↓reduceIte,PlanValTrace.ordered.injEq] at hval_tr
        have hrow_tr : rowExprTrace prev.ty.names (aggs.filterMap fun (_,a) => a.arg) (r₁[k]'hk1) =
            rowExprTrace prev.ty.names (aggs.filterMap fun (_,a) => a.arg) (r₂[k]'hk2) := by
          have := congrArg (·[k]?) hval_tr; simp [hk1,hk2] at this; exact this
        have hem : e ∈ aggs.filterMap fun (_,a) => a.arg := List.mem_filterMap.mpr ⟨x,hx,harg⟩
        obtain ⟨idx,hidx,hget⟩ := List.mem_iff_getElem.mp hem
        have htr_e : exprValidations [] (prev.ty.names.zip (r₁[k]'hk1)) e =
            exprValidations [] (prev.ty.names.zip (r₂[k]'hk2)) e := by
          have := congrArg (·[idx]?) hrow_tr
          simp only [rowExprTrace,List.getElem?_map,List.getElem?_eq_getElem hidx,hget,Option.map_some] at this
          exact Option.some.inj this
        exact (expr_ni_trust ((typed_lookup ht₁ hpj hb₁).2 _ (List.getElem_mem hk1))
          ((typed_lookup ht₂ hpj hb₂).2 _ (List.getElem_mem hk2)) hpr_k (hva x hx e harg) htr_e).1
          (by simpa [trustLevel] using hke) v₁ v₂ he₁ he₂)
      ev₁ ev₂
  | window j ns os ws =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw; obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨kl,ol,hkl,hol,hwm,hwo,hwf,hvw⟩ := valid_window_wins hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    exact projTable_window trustLevel (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hkl hol (hm.trans hwm) (ho.trans hwo) (hfs.trans hwf)
      (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
      (fun hd k hk1 hk2 x hx e harg hke v₁ v₂ he₁ he₂ => by
        simp only [TableTy.axes,trustLevel.keep_join_iff] at hd
        have hmt : prev.ty.membership.trust = .trusted := by simpa [trustLevel] using hd.1.1.1
        have hot : prev.ty.order.trust = .trusted := by simpa [trustLevel] using hd.1.1.2
        have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hd.1.1.1
        simp only [hd.1.1.2,↓reduceIte] at hpr
        have hpr_k : projRow trustLevel prev.ty.fields (r₁[k]'hk1) = projRow trustLevel prev.ty.fields (r₂[k]'hk2) := by
          have := congrArg (·[k]?) hpr; simp [hk1,hk2] at this; exact this
        unfold planValTrace at hval_tr
        have hne_u : (prev.ty.membership.trust == .untrusted) = false := by simp [hmt]
        simp only [opExprParent,opExprs,hpj,hb₁,hb₂,hne_u,hot,Bool.false_eq_true,
          beq_self_eq_true,↓reduceIte,PlanValTrace.ordered.injEq] at hval_tr
        have hrow_tr : rowExprTrace prev.ty.names (ws.filterMap fun (_,w) => w.arg) (r₁[k]'hk1) =
            rowExprTrace prev.ty.names (ws.filterMap fun (_,w) => w.arg) (r₂[k]'hk2) := by
          have := congrArg (·[k]?) hval_tr; simp [hk1,hk2] at this; exact this
        have hem : e ∈ ws.filterMap fun (_,w) => w.arg := List.mem_filterMap.mpr ⟨x,hx,harg⟩
        obtain ⟨idx,hidx,hget⟩ := List.mem_iff_getElem.mp hem
        have htr_e : exprValidations [] (prev.ty.names.zip (r₁[k]'hk1)) e =
            exprValidations [] (prev.ty.names.zip (r₂[k]'hk2)) e := by
          have := congrArg (·[idx]?) hrow_tr
          simp only [rowExprTrace,List.getElem?_map,List.getElem?_eq_getElem hidx,hget,Option.map_some] at this
          exact Option.some.inj this
        exact (expr_ni_trust ((typed_lookup ht₁ hpj hb₁).2 _ (List.getElem_mem hk1))
          ((typed_lookup ht₂ hpj hb₂).2 _ (List.getElem_mem hk2)) hpr_k (hvw x hx e harg) htr_e).1
          (by simpa [trustLevel] using hke) v₁ v₂ he₁ he₂)
      ev₁ ev₂
  | shuffle j =>
    unfold inferRaw at hraw; unfold releaseType at hraw
    simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      rw [htk] at hraw; simp only [Option.getD_some] at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      unfold authorize at hraw; split at hraw <;> try cases hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
      unfold evalPlan at ev₁ ev₂
      obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
      intro hmq
      have hmp : trustLevel.keep prev.ty.membership = true := by rwa [hm] at hmq
      have hpr := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hmp
      rw [hfs,ho,trustLevel_clear]
      cases hord : trustLevel.keep prev.ty.order with
      | true =>
        simp only [hord,↓reduceIte] at hpr ⊢
        have hlen : r₁.length = r₂.length := by have := congrArg List.length hpr; simpa using this
        rw [hperms] at ev₁
        unfold shuffleRows at ev₁ ev₂
        rw [hlen] at ev₁
        cases hf : perms₂.filter (fun (k,n,_) => k == i && n == r₂.length) with
        | nil => rw [hf] at ev₁; cases ev₁
        | cons hd tl =>
          rw [hf] at ev₁ ev₂
          cases tl with
          | cons _ _ => cases ev₁
          | nil =>
            dsimp only at ev₁ ev₂
            split at ev₁
            · rename_i hok
              simp only [hok,↓reduceIte,Except.ok.injEq] at ev₁ ev₂
              subst ev₁; subst ev₂
              exact projRow_drawRows hpr hd.2.2
            · cases ev₁
      | false =>
        simp only [hord,Bool.false_eq_true,↓reduceIte] at hpr ⊢
        have hperm_sh : ∀ {rs out' : Rows} {ps : List Permutation},
            shuffleRows i rs ps = .ok out' → out'.Perm rs := by
          intro rs out' ps hs
          unfold shuffleRows at hs
          cases hf : ps.filter (fun (k,n,_) => k == i && n == rs.length) with
          | nil => rw [hf] at hs; cases hs
          | cons hd tl =>
            rw [hf] at hs
            cases tl with
            | cons _ _ => cases hs
            | nil =>
              dsimp only at hs
              split at hs
              · rename_i hok; cases hs
                exact filterMap_perm_range rs hd.2.2 (beq_iff_eq.mp hok)
              · cases hs
        exact ((hperm_sh ev₁).map _).trans (hpr.trans ((hperm_sh ev₂).map _).symm)
  | declassify j n reason =>
    unfold inferRaw at hraw; unfold releaseType at hraw
    simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      rw [htk] at hraw; simp only [Option.getD_some] at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      split at hraw; · cases hraw
      obtain ⟨f,_,hraw⟩ := ok_bind hraw
      unfold authorize at hraw; split at hraw <;> try cases hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
      unfold evalPlan at ev₁ ev₂; dsimp only at ev₁ ev₂
      cases hb₁ : bags₁[j]? with
      | none => rw [hb₁] at ev₁; cases ev₁
      | some r₁ =>
        rw [hb₁] at ev₁; cases ev₁
        cases hb₂ : bags₂[j]? with
        | none => rw [hb₂] at ev₂; cases ev₂
        | some r₂ =>
          rw [hb₂] at ev₂; cases ev₂
          exact projTable_congr_trust (t₂ := prev.ty) (by rw [hm]) (by rw [ho]) (by rw [hfs]; simp)
            (by
              rw [hfs]; intro pair hp
              obtain ⟨fld,_,heq⟩ := zip_map_left prev.ty.fields _ pair hp; subst heq
              dsimp only; split
              · cases fld.label; rfl
              · rfl)
            (hprev j prev out₁ out₂ hj hpj hb₁ hb₂)
  | pseudonymize j n key version =>
    unfold inferRaw at hraw; unfold releaseType at hraw
    simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      rw [htk] at hraw; simp only [Option.getD_some] at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      obtain ⟨_,_,hraw⟩ := ok_bind hraw
      split at hraw; · cases hraw
      obtain ⟨f,_,hraw⟩ := ok_bind hraw
      obtain ⟨_,_,hraw⟩ := ok_bind hraw
      unfold authorize at hraw; split at hraw <;> try cases hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
      unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
      obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁; obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
      rw [hmacs] at ev₁
      have hfl_ps : qty.fields.length = prev.ty.fields.length ∧
          ∀ pair ∈ qty.fields.zip prev.ty.fields, pair.1.label.trust = pair.2.label.trust := by
        let mid : TableTy := {prev.ty with fields := prev.ty.fields.map (pseudoField n tags)}
        refine ⟨by rw [hfs]; exact (retain_fields_len mid _).trans (by simp [mid]),fun pair hp => ?_⟩
        obtain ⟨k,hk,hget⟩ := List.getElem_of_mem hp
        simp only [List.length_zip] at hk; simp only [List.getElem_zip] at hget
        have hlen_q : qty.fields.length = prev.ty.fields.length := by
          rw [hfs]; exact (retain_fields_len mid _).trans (by simp [mid])
        have hkl : k < prev.ty.fields.length := by omega
        have hret_lab := retain_fields_label_eq trustLevel mid (prev.ty.names.erase n)
        have hpair_m : ((retain mid (prev.ty.names.erase n)).fields[k]'(by rw [retain_fields_len]; simpa [mid] using hkl),
            mid.fields[k]'(by simpa [mid] using hkl)) ∈ (retain mid (prev.ty.names.erase n)).fields.zip mid.fields := by
          rw [List.mem_iff_getElem]
          exact ⟨k,by simp [retain_fields_len,mid,hkl],by rw [List.getElem_zip]⟩
        have hkm := hret_lab _ hpair_m
        have h1 : (qty.fields[k]'(by omega)).label.trust = (mid.fields[k]'(by simpa [mid] using hkl)).label.trust := by
          have : trustLevel.keep (qty.fields[k]'(by omega)).label = trustLevel.keep (mid.fields[k]'(by simpa [mid] using hkl)).label := by
            simpa [hfs] using hkm
          simp only [trustLevel] at this
          cases h1 : (qty.fields[k]'(by omega)).label.trust <;> cases h2 : (mid.fields[k]'(by simpa [mid] using hkl)).label.trust <;> simp_all
        rw [← hget,h1]
        simp only [mid,List.getElem_map,pseudoField]
        split
        · cases (prev.ty.fields[k]'hkl).label; rfl
        · rfl
      exact pseudo_trust_step (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
        hfl_ps (by rw [hm]; rfl) (by rw [ho]; rfl) (hprev j prev r₁ r₂ hj hpj hb₁ hb₂) ev₁ ev₂
  | groups j k person mode =>
    unfold inferRaw at hraw; unfold releaseType at hraw
    simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      rw [htk] at hraw; simp only [Option.getD_some] at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
      have hchk_j : inferPlan p j prev.op (some ctx) = .ok prev.ty :=
        (graph_checked hchk).2 (prev,j) (List.mem_zipIdx_iff_getElem?.mpr hpj)
      unfold evalPlan at ev₁ ev₂; dsimp only at ev₁ ev₂
      exact suppress_trust_step ht₁ ht₂ hprev hj hpj hchk_j hraw hfs hm ho ev₁ ev₂
  | cells j k person cols =>
    unfold inferRaw at hraw; unfold releaseType at hraw
    simp only [releasePoint] at hraw
    cases htk : (p.plans.take i)[j]? with
    | none => rw [htk] at hraw; cases hraw
    | some prev =>
      rw [htk] at hraw; simp only [Option.getD_some] at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp htk).1; simp at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at htk
      have hchk_j : inferPlan p j prev.op (some ctx) = .ok prev.ty :=
        (graph_checked hchk).2 (prev,j) (List.mem_zipIdx_iff_getElem?.mpr hpj)
      unfold evalPlan at ev₁ ev₂; dsimp only at ev₁ ev₂
      exact suppress_trust_step ht₁ ht₂ hprev hj hpj hchk_j hraw hfs hm ho ev₁ ev₂

end DanaCore
