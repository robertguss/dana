import DanaCore.ConfHelpers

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

private theorem mem_zip_map_right {α β : Type} (xs : List α) (f : α → β) {x : α} (hx : x ∈ xs) :
    (x,f x) ∈ xs.zip (xs.map f) := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.mem_cons]
    rcases List.mem_cons.mp hx with rfl|htl
    · exact Or.inl rfl
    · exact Or.inr (ih htl)

private theorem lowTable_of_congr {L : TagSet} {t₁ t₂ : TableTy} {a b : Rows}
    (hm : t₁.membership = t₂.membership) (ho : t₁.order = t₂.order)
    (hl : t₁.fields.length = t₂.fields.length)
    (hlab : ∀ pair ∈ t₁.fields.zip t₂.fields, (confLevel L).keep pair.1.label = (confLevel L).keep pair.2.label)
    (h : lowTable L t₂ a b) : lowTable L t₁ a b :=
  projTable_rename (confLevel L) hm ho hl hlab h

theorem evalPlan_conf_step {L : TagSet} {p : Program} {ctx : Context} {i : Nat} {q : Plan}
    {inputs₁ inputs₂ : Array (Rows × Rows)} {bags₁ bags₂ : Array Rows}
    {perms₁ perms₂ : List Permutation} {macs₁ macs₂ : List MacEntry} {out₁ out₂ : Rows}
    (hchk : check p (some ctx) = .ok ())
    (hq : p.plans[i]? = some q)
    (ht₁ : typedBags p bags₁) (ht₂ : typedBags p bags₂)
    (hins : ∀ (j : Nat) (s : Source) (p₁ p₂ : Rows × Rows), p.sources[j]? = some s →
      inputs₁[j]? = some p₁ → inputs₂[j]? = some p₂ →
      lowTable L s.ty.accepted p₁.1 p₂.1 ∧
      (∀ badTy, s.ty.quarantine = some badTy → lowTable L badTy p₁.2 p₂.2))
    (hprev : ∀ (j : Nat) (prev : Plan) (r₁ r₂ : Rows), j < i → p.plans[j]? = some prev →
      bags₁[j]? = some r₁ → bags₂[j]? = some r₂ → lowTable L prev.ty r₁ r₂)
    (hmacs : macs₁ = macs₂)
    (ev₁ : evalPlan p i q inputs₁ bags₁ perms₁ macs₁ = .ok out₁)
    (ev₂ : evalPlan p i q inputs₂ bags₂ perms₂ macs₂ = .ok out₂)
    (hrel : ∀ before, baselineReleaseType p i q.op ctx = some before →
      newlyVisible L before q.ty = true → disclosure L q.ty out₁ = disclosure L q.ty out₂)
    (hshuf : ∀ j prev, q.op = .shuffle j → p.plans[j]? = some prev →
      q.ty.membership.within L = true → q.ty.order.within L = true →
      out₁.map (visibleRow L q.ty) = out₂.map (visibleRow L q.ty)) :
    lowTable L q.ty out₁ out₂ := by
  have hinf : inferPlan p i q.op (some ctx) = .ok q.ty :=
    (graph_checked hchk).2 (q,i) (List.mem_zipIdx_iff_getElem?.mpr hq)
  obtain ⟨raw,hraw,hfs,hm,ho,_,_⟩ := inferPlan_raw_fields hinf
  rcases q with ⟨qty,qop⟩
  dsimp only at hinf hraw hfs hm ho hq ev₁ ev₂ hrel hshuf ⊢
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
      | some pair₁ =>
        rw [hi₁] at ev₁
        cases hi₂ : inputs₂[j]? with
        | none => rw [hi₂] at ev₂; cases ev₂
        | some pair₂ =>
          rw [hi₂] at ev₂
          injection ev₁ with e₁; injection ev₂ with e₂; subst e₁; subst e₂
          obtain ⟨hacc,hbad⟩ := hins j s pair₁ pair₂ hs hi₁ hi₂
          cases arm with
          | ok =>
            simp only [beq_self_eq_true,↓reduceIte] at hraw ⊢
            injection hraw with hr; subst hr
            exact lowTable_of_congr hm ho (by rw [hfs]) (by rw [hfs]; exact zip_self_label_eq _) hacc
          | bad =>
            simp only [beq_iff_eq,reduceCtorEq,↓reduceIte] at hraw ⊢
            cases hqt : s.ty.quarantine with
            | none => rw [hqt] at hraw; cases hraw
            | some badTy =>
              rw [hqt] at hraw; injection hraw with hr; subst hr
              exact lowTable_of_congr hm ho (by rw [hfs]) (by rw [hfs]; exact zip_self_label_eq _) (hbad badTy hqt)
  | select j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,h1,hraw⟩ := ok_bind hraw
    obtain ⟨_,h2,hraw⟩ := ok_bind hraw
    obtain ⟨fs,hfls,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    let mid : TableTy := {prev.ty with fields := fs}
    have hnames : qty.names = mid.names := by
      unfold TableTy.names; rw [hfs]; exact retain_names mid ns
    rw [hnames]
    have hmid := projTable_select_drop (confLevel L) (out := mid) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      rfl rfl (mapM_lookup_fields hfls) (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
    exact lowTable_of_congr (by simpa [retain] using hm) (by simpa [retain] using ho)
      (by rw [hfs]; exact retain_fields_len mid ns) (by rw [hfs]; exact retain_fields_label_eq (confLevel L) mid ns) hmid
  | drop j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,h1,hraw⟩ := ok_bind hraw
    obtain ⟨_,h2,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    have htb₁ := typed_lookup ht₁ hpj hb₁
    let fs := prev.ty.fields.filter fun f => !ns.contains f.name
    let mid : TableTy := {prev.ty with fields := fs}
    have hnames : qty.names = mid.names := by
      unfold TableTy.names; rw [hfs]; exact retain_names mid (fs.map Field.name)
    rw [hnames]
    have hsub : ∀ f ∈ mid.fields, prev.ty.fields.find? (·.name == f.name) = some f := fun f hf =>
      lookup_find_nodup htb₁.1 (List.mem_filter.mp hf).1
    have hmid := projTable_select_drop (confLevel L) (out := mid) htb₁ (typed_lookup ht₂ hpj hb₂)
      rfl rfl hsub (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
    exact lowTable_of_congr (by simpa [retain] using hm) (by simpa [retain] using ho)
      (by rw [hfs]; exact retain_fields_len mid _) (by rw [hfs]; exact retain_fields_label_eq (confLevel L) mid _) hmid
  | rename j pairs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,h1,hraw⟩ := ok_bind hraw
    obtain ⟨_,h2,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂; dsimp only at ev₁ ev₂
    cases hb₁ : bags₁[j]? with
    | none => rw [hb₁] at ev₁; cases ev₁
    | some r₁ =>
      rw [hb₁] at ev₁; injection ev₁ with e₁; subst e₁
      cases hb₂ : bags₂[j]? with
      | none => rw [hb₂] at ev₂; cases ev₂
      | some r₂ =>
        rw [hb₂] at ev₂; injection ev₂ with e₂; subst e₂
        have hlen : qty.fields.length = prev.ty.fields.length := by rw [hfs]; simp
        have hlab : ∀ pair ∈ qty.fields.zip prev.ty.fields, (confLevel L).keep pair.1.label = (confLevel L).keep pair.2.label := by
          rw [hfs]; intro pair hp
          obtain ⟨x,_,rfl⟩ := zip_map_left prev.ty.fields _ pair hp; rfl
        exact projTable_rename (confLevel L) (t := prev.ty) hm ho hlen hlab (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | redact j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,h1,hraw⟩ := ok_bind hraw
    obtain ⟨_,h2,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    let rfs := prev.ty.fields.map fun f => if ns.contains f.name then
      Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,tableOrigins prev.ty (readAncestors p i j) i⟩ .raw else f
    let mid : TableTy := {prev.ty with fields := rfs}
    have hrl : mid.fields.length = prev.ty.fields.length := by simp [mid,rfs]
    have hrlab : ∀ k (hk : k < prev.ty.fields.length),
        (confLevel L).keep (mid.fields[k]'(by omega)).label =
          if ns.contains (prev.ty.fields[k]'hk).name then true else (confLevel L).keep (prev.ty.fields[k]'hk).label := by
      intro k hk
      simp only [mid,rfs,List.getElem_map]
      cases hnc : ns.contains (prev.ty.fields[k]'hk).name <;> simp [confLevel,Label.within,bottom]
    have hmid := projTable_redact (confLevel L) (out := mid) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      rfl rfl hrl hrlab (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
    exact lowTable_of_congr (by simpa [retain] using hm) (by simpa [retain] using ho)
      (by rw [hfs]; exact retain_fields_len mid _) (by rw [hfs]; exact retain_fields_label_eq (confLevel L) mid _) hmid
  | limit j n =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    cases hraw
    unfold evalPlan at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_limit (confLevel L) hm ho hfs (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | sort j os =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,h1,hraw⟩ := ok_bind hraw
    obtain ⟨ol,hol,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_sort (confLevel L) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hm ho hfs hol (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | distinct j =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,h1,hraw⟩ := ok_bind hraw
    obtain ⟨kl,hkl,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    have hfl : qty.fields = prev.ty.fields := by
      have hd : (Op.distinct j != Op.distinct j) = false := by
        change (!(j == j)) = false; simp
      exact hfs.trans ((List.map_congr_left fun f _ => by simp [hd]).trans (List.map_id _))
    exact projTable_distinct (confLevel L) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hm ho hfl hkl (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | dedupe j ns =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,h1,hraw⟩ := ok_bind hraw
    obtain ⟨kl,hkl,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    have hlen : qty.fields.length = prev.ty.fields.length := by rw [hfs]; simp
    have hlab : ∀ pair ∈ qty.fields.zip prev.ty.fields, (confLevel L).keep pair.1.label = (confLevel L).keep pair.2.label := by
      rw [hfs]; intro pair hp
      obtain ⟨x,_,rfl⟩ := zip_map_left prev.ty.fields _ pair hp
      dsimp only; split <;> rfl
    exact projTable_dedupe (confLevel L) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      hm ho hlen hlab hkl (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | union a b =>
    unfold inferRaw at hraw
    obtain ⟨ta,hta,hraw⟩ := ok_bind hraw
    obtain ⟨tb,htb,hraw⟩ := ok_bind hraw
    obtain ⟨ha,pa,hpa,rfl⟩ := priorTy_some hta
    obtain ⟨hb,pb,hpb,rfl⟩ := priorTy_some htb
    obtain ⟨_,hnames,hraw⟩ := ok_bind hraw
    obtain ⟨ufs,hufs,hraw⟩ := ok_bind hraw
    cases hraw
    unfold evalPlan at ev₁ ev₂
    obtain ⟨ra₁,hba₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨rb₁,hbb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨ra₂,hba₂,ev₂⟩ := eval_bags_lookup ev₂
    obtain ⟨rb₂,hbb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    have hneq : pa.ty.fields.length = pb.ty.fields.length := by
      simp only [require,beq_iff_eq] at hnames
      split at hnames <;> try cases hnames
      rename_i hne
      have := congrArg List.length hne; simpa [TableTy.names] using this
    have hulen : qty.fields.length = pa.ty.fields.length := by
      rw [hfs,canonicalizeFields_length,mapM_length hufs,List.length_zip,hneq,Nat.min_self]
    have hulab : ∀ k (hk : k < pa.ty.fields.length),
        (qty.fields[k]'(by omega)).label = (pa.ty.fields[k]'hk).label.join (pb.ty.fields[k]'(by omega)).label := by
      intro k hk
      have hstep := mapM_getElem hufs (k := k) (by simp [hneq]; omega)
      unfold unionField at hstep
      simp only [List.getElem_zip] at hstep
      obtain ⟨_,hreq,hstep⟩ := ok_bind hstep
      injection hstep with hfk
      have hqeq : (qty.fields[k]'(by omega)).label = (ufs[k]'(by rw [mapM_length hufs]; simp [hneq]; omega)).label := by
        simp [hfs,canonicalizeFields,canonicalizeField]
      rw [hqeq,← hfk]
    have hw₁ : ∀ pair ∈ pa.ty.fields.zip qty.fields, (confLevel L).keep pair.2.label = true → (confLevel L).keep pair.1.label = true := by
      intro pair hp h2
      obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hp
      simp only [List.length_zip] at hk
      simp only [List.getElem_zip] at heq
      rw [← heq] at h2 ⊢
      have hk' : k < pa.ty.fields.length := by omega
      have hlb := hulab k hk'
      rw [hlb] at h2; exact ((within_join _ _ _).mp h2).1
    have hw₂ : ∀ pair ∈ pb.ty.fields.zip qty.fields, (confLevel L).keep pair.2.label = true → (confLevel L).keep pair.1.label = true := by
      intro pair hp h2
      obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hp
      simp only [List.length_zip] at hk
      simp only [List.getElem_zip] at heq
      rw [← heq] at h2 ⊢
      have hk' : k < pa.ty.fields.length := by omega
      have hlb := hulab k hk'
      rw [hlb] at h2; exact ((within_join _ _ _).mp h2).2
    exact projTable_union (confLevel L) (typed_lookup ht₁ hpa hba₁) (typed_lookup ht₂ hpa hba₂)
      (typed_lookup ht₁ hpb hbb₁) (typed_lookup ht₂ hpb hbb₂) hm ho hulen.symm (by omega) hw₁ hw₂
      (hprev a pa ra₁ ra₂ ha hpa hba₁ hba₂) (hprev b pb rb₁ rb₂ hb hpb hbb₁ hbb₂)
  | longer j cols n v =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨first,cl,g,hcl,hlm,hlo,hll,hllab⟩ := longerType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_longer (confLevel L) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
      (hm.trans hlm) (ho.trans hlo) (tableOrigins prev.ty (readAncestors p i j) i) n v first cl g hcl (by rw [hfs]; exact hll)
      (by rw [hfs]; exact hllab (confLevel L)) (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
  | join k a b ns =>
    unfold inferRaw at hraw
    obtain ⟨ta,hta,hraw⟩ := ok_bind hraw
    obtain ⟨tb,htb,hraw⟩ := ok_bind hraw
    obtain ⟨ha,pa,hpa,rfl⟩ := priorTy_some hta
    obtain ⟨hb,pb,hpb,rfl⟩ := priorTy_some htb
    obtain ⟨la,lb,hla,hlb,hjm,hjo,hjf⟩ := joinType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpa,hpb] at ev₁ ev₂
    obtain ⟨ra₁,hba₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨rb₁,hbb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨ra₂,hba₂,ev₂⟩ := eval_bags_lookup ev₂
    obtain ⟨rb₂,hbb₂,ev₂⟩ := eval_bags_lookup ev₂
    cases ev₁; cases ev₂
    exact projTable_join (confLevel L) (typed_lookup ht₁ hpa hba₁) (typed_lookup ht₂ hpa hba₂)
      (typed_lookup ht₁ hpb hbb₁) (typed_lookup ht₂ hpb hbb₂)
      (hm.trans hjm) (ho.trans hjo) (hfs.trans hjf) hla hlb
      (hprev a pa ra₁ ra₂ ha hpa hba₁ hba₂) (hprev b pb rb₁ rb₂ hb hpb hbb₁ hbb₂)
  | wider j n v cols =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨nf,vf,kl,hnf,hvf,hkl,hwm,hwo,hwlen,hwlab⟩ := widerType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    exact projTable_wider (confLevel L) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂) hnf hvf hkl
      (hm.trans hwm) (ho.trans hwo) (by rw [hfs]; exact hwlen) (by rw [hfs]; exact hwlab (confLevel L))
      (hprev j prev r₁ r₂ hj hpj hb₁ hb₂) ev₁ ev₂
  | «where» j e =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨_,hreq,hraw⟩ := ok_bind hraw
    simp only [require,Bool.and_eq_true] at hreq
    split at hreq <;> try cases hreq
    rename_i hcond
    cases hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    have htb₁ := typed_lookup ht₁ hpj hb₁
    have htb₂ := typed_lookup ht₂ hpj hb₂
    intro hmem
    rw [hm] at hmem
    obtain ⟨hm_p,he_vis⟩ := (within_join _ _ _).mp hmem
    have hp := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hm_p
    rw [ho]
    cases hord : prev.ty.order.within L with
    | true =>
      have hoq : ((prev.ty.membership.join e.label).join prev.ty.order).within L = true :=
        (within_join _ _ _).mpr ⟨hmem,hord⟩
      simp only [hord,↓reduceIte] at hp
      simp only [hoq,↓reduceIte]
      exact projTable_where_ordered (confLevel L) (out := qty) hfs hp
        (fun k hk₁ hk₂ v₁ v₂ evx₁ evx₂ =>
          have hrow_eq : visibleRow L prev.ty (r₁[k]'hk₁) = visibleRow L prev.ty (r₂[k]'hk₂) := by
            have := congrArg (fun l => l[k]?) hp
            simp only [List.getElem?_map,List.getElem?_eq_getElem hk₁,List.getElem?_eq_getElem hk₂,Option.map_some,Option.some.injEq] at this
            exact this
          expr_ni_conf_val L (htb₁.2 _ (List.getElem_mem hk₁)) (htb₂.2 _ (List.getElem_mem hk₂))
            hrow_eq hcond.1 he_vis evx₁ evx₂)
        ev₁ ev₂
    | false =>
      have hoq : ((prev.ty.membership.join e.label).join prev.ty.order).within L = false := by
        cases h : ((prev.ty.membership.join e.label).join prev.ty.order).within L with
        | false => rfl
        | true => exact absurd ((within_join _ _ _).mp h).2 (by simp [hord])
      simp only [hord,Bool.false_eq_true,↓reduceIte] at hp
      simp only [hoq,Bool.false_eq_true,↓reduceIte]
      exact projTable_where_perm (confLevel L) (out := qty) hfs hp
        (fun x₁ h1 x₂ h2 heq v₁ v₂ evx₁ evx₂ =>
          expr_ni_conf_val L (htb₁.2 x₁ h1) (htb₂.2 x₂ h2) heq hcond.1 he_vis evx₁ evx₂)
        ev₁ ev₂
  | derive j xs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨rfs,hdm,hdo,hdlen,hdnames,hdlab,hval,hdf⟩ := deriveType_facts hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    have htb₁ := typed_lookup ht₁ hpj hb₁
    have htb₂ := typed_lookup ht₂ hpj hb₂
    let mid : TableTy := {qty with fields := rfs}
    have hqnames : qty.names = mid.names := by
      unfold TableTy.names; rw [hfs]; exact hdnames
    rw [hqnames] at ev₁ ev₂
    have hval_lu : ∀ n e, xs.lookup n = some e → validExpr prev.ty.fields e = true := by
      intro n e hlu
      have aux : ∀ ys : List NamedExpr, ys.lookup n = some e → (∀ y ∈ ys, validExpr prev.ty.fields y.2 = true) → validExpr prev.ty.fields e = true := by
        intro ys
        induction ys with
        | nil => intro h _; cases h
        | cons y ys ih =>
          intro h hy; simp only [List.lookup] at h
          split at h
          · injection h with he; subst he; exact hy y List.mem_cons_self
          · exact ih h (fun z hz => hy z (List.mem_cons_of_mem _ hz))
      exact aux xs hlu hval
    have hmid : lowTable L mid out₁ out₂ := by
      intro hmem
      have hmem' : prev.ty.membership.within L = true := by simpa [mid,hm,hdm] using hmem
      have hp := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hmem'
      change if qty.order.within L = true then _ else _
      rw [ho,hdo]
      cases hord : prev.ty.order.within L with
      | true =>
        simp only [hord,↓reduceIte] at hp ⊢
        exact derive_ordered_eq (confLevel L) (out := mid) htb₁ htb₂ hp hdf
          (fun k hk₁ hk₂ n e hlu hke v₁ v₂ evx₁ evx₂ =>
            have hrow_eq : visibleRow L prev.ty (r₁[k]'hk₁) = visibleRow L prev.ty (r₂[k]'hk₂) := by
              have := congrArg (fun l => l[k]?) hp
              simp only [List.getElem?_map,List.getElem?_eq_getElem hk₁,List.getElem?_eq_getElem hk₂,Option.map_some,Option.some.injEq] at this
              exact this
            expr_ni_conf_val L (htb₁.2 _ (List.getElem_mem hk₁)) (htb₂.2 _ (List.getElem_mem hk₂))
              hrow_eq (hval_lu n e hlu) hke evx₁ evx₂)
          ev₁ ev₂
      | false =>
        simp only [hord,Bool.false_eq_true,↓reduceIte] at hp ⊢
        exact derive_perm_eq (confLevel L) (out := mid) htb₁ htb₂ hp hdf
          (fun x₁ h1 x₂ h2 heq n e hlu hke v₁ v₂ evx₁ evx₂ =>
            expr_ni_conf_val L (htb₁.2 x₁ h1) (htb₂.2 x₂ h2) heq (hval_lu n e hlu) hke evx₁ evx₂)
          ev₁ ev₂
    exact lowTable_of_congr (t₂ := mid) rfl rfl (by rw [hfs]; exact hdlen) (by rw [hfs]; exact hdlab (confLevel L)) hmid
  | summarize j ns aggs =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨kl,keys,hkl,hkeys,hsm,hso,hslen,hslab,hval⟩ := valid_summary_aggs hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    have htb₁ := typed_lookup ht₁ hpj hb₁
    have htb₂ := typed_lookup ht₂ hpj hb₂
    exact projTable_summarize (confLevel L) htb₁ htb₂ hkl hkeys
      (hm.trans hsm) (ho.trans hso) (by rw [hfs]; exact hslen) (by rw [hfs]; exact hslab (confLevel L))
      (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
      (fun hd k hk₁ hk₂ x hx e he hke v₁ v₂ evx₁ evx₂ => by
        obtain ⟨hax,_⟩ := (within_join _ _ _).mp hd
        obtain ⟨hm_p,ho_p⟩ := (within_join _ _ _).mp hax
        have hp := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hm_p
        simp only [ho_p,↓reduceIte] at hp
        have hrow_eq : visibleRow L prev.ty (r₁[k]'hk₁) = visibleRow L prev.ty (r₂[k]'hk₂) := by
          have := congrArg (fun l => l[k]?) hp
          simp only [List.getElem?_map,List.getElem?_eq_getElem hk₁,List.getElem?_eq_getElem hk₂,Option.map_some,Option.some.injEq] at this
          exact this
        exact expr_ni_conf_val L (htb₁.2 _ (List.getElem_mem hk₁)) (htb₂.2 _ (List.getElem_mem hk₂))
          hrow_eq (hval x hx e he) hke evx₁ evx₂)
      ev₁ ev₂
  | window j ns os wins =>
    unfold inferRaw at hraw
    obtain ⟨t,ht,hraw⟩ := ok_bind hraw
    obtain ⟨hj,prev,hpj,rfl⟩ := priorTy_some ht
    obtain ⟨kl,ol,hkl,hol,hwm,hwo,hwf,hval⟩ := valid_window_wins hraw
    unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
    obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
    obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
    have htb₁ := typed_lookup ht₁ hpj hb₁
    have htb₂ := typed_lookup ht₂ hpj hb₂
    exact projTable_window (confLevel L) htb₁ htb₂ hkl hol
      (hm.trans hwm) (ho.trans hwo) (hfs.trans hwf)
      (hprev j prev r₁ r₂ hj hpj hb₁ hb₂)
      (fun hd k hk₁ hk₂ x hx e he hke v₁ v₂ evx₁ evx₂ => by
        obtain ⟨hax1,_⟩ := (within_join _ _ _).mp hd
        obtain ⟨hax,_⟩ := (within_join _ _ _).mp hax1
        obtain ⟨hm_p,ho_p⟩ := (within_join _ _ _).mp hax
        have hp := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ hm_p
        simp only [ho_p,↓reduceIte] at hp
        have hrow_eq : visibleRow L prev.ty (r₁[k]'hk₁) = visibleRow L prev.ty (r₂[k]'hk₂) := by
          have := congrArg (fun l => l[k]?) hp
          simp only [List.getElem?_map,List.getElem?_eq_getElem hk₁,List.getElem?_eq_getElem hk₂,Option.map_some,Option.some.injEq] at this
          exact this
        exact expr_ni_conf_val L (htb₁.2 _ (List.getElem_mem hk₁)) (htb₂.2 _ (List.getElem_mem hk₂))
          hrow_eq (hval x hx e he) hke evx₁ evx₂)
      ev₁ ev₂
  | shuffle j =>
    unfold inferRaw releaseType at hraw
    simp only [releasePoint,Option.getD_some] at hraw
    cases hpt : (p.plans.take i)[j]? with
    | none => rw [hpt] at hraw; cases hraw
    | some prev =>
      rw [hpt] at hraw; dsimp only at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      unfold authorize at hraw; split at hraw <;> try cases hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp hpt).1; rw [List.length_take] at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at hpt
      intro hmem
      cases hord : qty.order.within L with
      | true =>
        simp only [↓reduceIte]
        exact hshuf j prev rfl hpj hmem hord
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        obtain ⟨r₁,hb₁,_⟩ := eval_bags_lookup (by unfold evalPlan at ev₁; exact ev₁)
        obtain ⟨r₂,hb₂,_⟩ := eval_bags_lookup (by unfold evalPlan at ev₂; exact ev₂)
        have hp₁ : out₁.Perm r₁ := shuffle_result p i qty j inputs₁ bags₁ perms₁ macs₁ r₁ out₁ hb₁ ev₁
        have hp₂ : out₂.Perm r₂ := shuffle_result p i qty j inputs₂ bags₂ perms₂ macs₂ r₂ out₂ hb₂ ev₂
        have hprev' := hprev j prev r₁ r₂ hj hpj hb₁ hb₂ (by rwa [← hm])
        have hpp : (r₁.map (visibleRow L prev.ty)).Perm (r₂.map (visibleRow L prev.ty)) := by
          cases ho_p : prev.ty.order.within L with
          | true => simp only [ho_p,↓reduceIte] at hprev'; rw [hprev']
          | false => simpa [ho_p] using hprev'
        have hvis_eq : visibleRow L qty = visibleRow L prev.ty := by
          funext r; unfold visibleRow; rw [hfs]
        rw [hvis_eq]
        exact (hp₁.map _).trans (hpp.trans (hp₂.map _).symm)
  | declassify j n reason =>
    unfold inferRaw releaseType at hraw
    simp only [releasePoint,Option.getD_some] at hraw
    cases hpt : (p.plans.take i)[j]? with
    | none => rw [hpt] at hraw; cases hraw
    | some prev =>
      rw [hpt] at hraw; dsimp only at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      split at hraw
      · cases hraw
      obtain ⟨f,_,hraw⟩ := ok_bind hraw
      unfold authorize at hraw; split at hraw <;> try cases hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp hpt).1; rw [List.length_take] at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at hpt
      have hbase : baselineReleaseType p i (.declassify j n reason) ctx = some prev.ty := by
        simp [baselineReleaseType,releasePoint,hpt]
      cases hnew : newlyVisible L prev.ty qty with
      | true => exact disclosure_lowTable (hrel prev.ty hbase hnew)
      | false =>
        unfold evalPlan at ev₁ ev₂; dsimp only at ev₁ ev₂
        cases hb₁ : bags₁[j]? with
        | none => rw [hb₁] at ev₁; cases ev₁
        | some r₁ =>
          rw [hb₁] at ev₁; injection ev₁ with e₁; subst e₁
          cases hb₂ : bags₂[j]? with
          | none => rw [hb₂] at ev₂; cases ev₂
          | some r₂ =>
            rw [hb₂] at ev₂; injection ev₂ with e₂; subst e₂
            intro hmem
            obtain ⟨_,hbf⟩ := newlyVisible_false_fields hnew hmem
            have hlen : qty.fields.length = prev.ty.fields.length := by rw [hfs]; simp
            have hlab : ∀ pair ∈ qty.fields.zip prev.ty.fields,
                (confLevel L).keep pair.1.label = (confLevel L).keep pair.2.label := by
              rw [hfs]
              intro pair hp
              obtain ⟨x,hx,rfl⟩ := zip_map_left prev.ty.fields
                (fun x => if x.name == n then {x with label := x.label.clear tags} else x) pair hp
              have hmem_z : (x,if x.name == n then {x with label := x.label.clear tags} else x) ∈ prev.ty.fields.zip qty.fields := by
                rw [hfs]; exact mem_zip_map_right prev.ty.fields _ hx
              cases h2 : (if x.name == n then {x with label := x.label.clear tags} else x).label.within L with
              | true =>
                dsimp only [confLevel]; rw [h2,hbf _ hmem_z h2]
              | false =>
                cases h1 : x.label.within L with
                | false => dsimp only [confLevel]; rw [h1,h2]
                | true =>
                  by_cases hxn : (x.name == n) = true
                  · simp only [hxn,↓reduceIte] at h2
                    exact absurd (clear_within_fwd h1) (by rw [h2]; decide)
                  · simp only [hxn,Bool.false_eq_true,↓reduceIte,h1] at h2; cases h2
            exact projTable_rename (confLevel L) (t := prev.ty) hm ho hlen hlab (hprev j prev r₁ r₂ hj hpj hb₁ hb₂) hmem
  | pseudonymize j n key ver =>
    unfold inferRaw releaseType at hraw
    simp only [releasePoint,Option.getD_some] at hraw
    cases hpt : (p.plans.take i)[j]? with
    | none => rw [hpt] at hraw; cases hraw
    | some prev =>
      rw [hpt] at hraw; dsimp only at hraw
      obtain ⟨tags,_,hraw⟩ := ok_bind hraw
      obtain ⟨_,h1,hraw⟩ := ok_bind hraw
      split at hraw
      · cases hraw
      obtain ⟨f,_,hraw⟩ := ok_bind hraw
      obtain ⟨_,h2,hraw⟩ := ok_bind hraw
      unfold authorize at hraw; split at hraw <;> try cases hraw
      have hj : j < i := by have := (List.getElem?_eq_some_iff.mp hpt).1; rw [List.length_take] at this; omega
      have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at hpt
      let mid0 : TableTy := {prev.ty with fields := prev.ty.fields.map (pseudoField n [])}
      let mid1 : TableTy := {prev.ty with fields := prev.ty.fields.map (pseudoField n tags)}
      let before := retain mid0 (prev.ty.names.erase n)
      have hbase : baselineReleaseType p i (.pseudonymize j n key ver) ctx = some before := by
        simp [baselineReleaseType,releasePoint,hpt,before,mid0]
      cases hnew : newlyVisible L before qty with
      | true => exact disclosure_lowTable (hrel before hbase hnew)
      | false =>
        intro hmem
        obtain ⟨_,hbf⟩ := newlyVisible_false_fields hnew hmem
        unfold evalPlan at ev₁ ev₂; simp only [hpj] at ev₁ ev₂
        obtain ⟨r₁,hb₁,ev₁⟩ := eval_bags_lookup ev₁
        obtain ⟨r₂,hb₂,ev₂⟩ := eval_bags_lookup ev₂
        subst hmacs
        have hno : ∀ x ∈ prev.ty.fields, (pseudoField n tags x).label.within L = true → x.label.within L = true := by
          intro x hx hpx
          let g := fun (f : Field) =>
            {f with grain := ⟨f.grain.risk,orderedOrigins (f.grain.origins.map fun (o : Origin) =>
              if subsetNames o.determinant (prev.ty.names.erase n) then o else ⟨o.plan,o.stream,[]⟩)⟩}
          have hmem_z : (g (pseudoField n [] x),g (pseudoField n tags x)) ∈ before.fields.zip qty.fields := by
            rw [hfs]; simp only [before,retain,mid0,List.map_map]
            exact mem_zip_map_pair prev.ty.fields (g ∘ pseudoField n []) (g ∘ pseudoField n tags) hx
          have h0 : (pseudoField n [] x).label.within L = true := hbf _ hmem_z hpx
          unfold pseudoField at h0
          by_cases hxn : (x.name == n) = true
          · simp only [hxn,↓reduceIte] at h0
            have hc : x.label.clear [] = x.label := by cases x.label; simp [Label.clear]
            rwa [hc] at h0
          · simpa [hxn] using h0
        have hmid := evalPlan_pseudo_nonnew (out := mid1) (typed_lookup ht₁ hpj hb₁) (typed_lookup ht₂ hpj hb₂)
          rfl rfl rfl (hprev j prev r₁ r₂ hj hpj hb₁ hb₂) hno ev₁ ev₂
        exact lowTable_of_congr (by simpa [retain] using hm) (by simpa [retain] using ho)
          (by rw [hfs]; exact retain_fields_len mid1 _) (by rw [hfs]; exact retain_fields_label_eq (confLevel L) mid1 _) hmid hmem
  | groups j k person mode =>
    unfold inferRaw at hraw
    obtain ⟨before,hbase,_⟩ := release_baseline_facts hraw
    cases hnew : newlyVisible L before qty with
    | true => exact disclosure_lowTable (hrel before hbase hnew)
    | false =>
      unfold releaseType at hraw; simp only [releasePoint,Option.getD_some] at hraw
      cases hpt : (p.plans.take i)[j]? with
      | none => rw [hpt] at hraw; cases hraw
      | some prev =>
        rw [hpt] at hraw; dsimp only at hraw
        obtain ⟨tags,_,hsup⟩ := ok_bind hraw
        have hj : j < i := by have := (List.getElem?_eq_some_iff.mp hpt).1; rw [List.length_take] at this; omega
        have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at hpt
        have hbase_ok : suppressionType p prev {ctx with approvals := [], coarser := []} [] [] k person (mode == .drop) none = .ok before := by
          simp only [baselineReleaseType,releasePoint,hpt] at hbase
          cases hst : suppressionType p prev {ctx with approvals := [], coarser := []} [] [] k person (mode == .drop) none with
          | error _ => rw [hst] at hbase; cases hbase
          | ok b => rw [hst] at hbase; injection hbase with heq; subst heq; rfl
        have hchk_j : inferPlan p j prev.op (some ctx) = .ok prev.ty :=
          (graph_checked hchk).2 (prev,j) (List.mem_zipIdx_iff_getElem?.mpr hpj)
        exact suppress_step_low ht₁ ht₂ hprev hj hpj hchk_j hsup hbase_ok hfs ho hnew ev₁ ev₂
  | cells j k person cols =>
    unfold inferRaw at hraw
    obtain ⟨before,hbase,_⟩ := release_baseline_facts hraw
    cases hnew : newlyVisible L before qty with
    | true => exact disclosure_lowTable (hrel before hbase hnew)
    | false =>
      unfold releaseType at hraw; simp only [releasePoint,Option.getD_some] at hraw
      cases hpt : (p.plans.take i)[j]? with
      | none => rw [hpt] at hraw; cases hraw
      | some prev =>
        rw [hpt] at hraw; dsimp only at hraw
        obtain ⟨tags,_,hsup⟩ := ok_bind hraw
        have hj : j < i := by have := (List.getElem?_eq_some_iff.mp hpt).1; rw [List.length_take] at this; omega
        have hpj : p.plans[j]? = some prev := by rwa [List.getElem?_take_of_lt hj] at hpt
        have hbase_ok : suppressionType p prev {ctx with approvals := [], coarser := []} [] [] k person false (some cols) = .ok before := by
          simp only [baselineReleaseType,releasePoint,hpt] at hbase
          cases hst : suppressionType p prev {ctx with approvals := [], coarser := []} [] [] k person false (some cols) with
          | error _ => rw [hst] at hbase; cases hbase
          | ok b => rw [hst] at hbase; injection hbase with heq; subst heq; rfl
        have hchk_j : inferPlan p j prev.op (some ctx) = .ok prev.ty :=
          (graph_checked hchk).2 (prev,j) (List.mem_zipIdx_iff_getElem?.mpr hpj)
        exact suppress_step_low ht₁ ht₂ hprev hj hpj hchk_j hsup hbase_ok hfs ho hnew ev₁ ev₂

end DanaCore
