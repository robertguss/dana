import DanaCore.FieldLineage

namespace DanaCore

def lineageParents (p : Program) (inputs : Array (Rows × Rows)) (i : Nat) (bags : Array Rows) (prior : Nat → AnnotatedBag) :=
  ∀ j t, priorTy p i j = .ok t →
    ∃ q, p.plans[j]? = some q ∧ q.ty = t ∧ (prior j).ty = t ∧
      bags[j]? = some (prior j).rows ∧ ValidBag p inputs j (prior j)

def preservesCurrent (op : Op) :=
  ∀ p i ctx t inputs bags perms macs ys prior,
    check p ctx = .ok () → lineageParents p inputs i bags prior → typedBag t ys →
    inferRaw p i op ctx = .ok t →
    evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys →
    currentFields t.fields ys (planDeps p i op perms prior)

theorem summary_current (j ns aggs) : preservesCurrent (.summarize j ns aggs) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  simp only [evalPlan,plan,lookup,← ty] at run
  rw [← ty] at check
  exact summary_lineage _ _ _ _ _ _ _ valid.good typed.1 check run

theorem wider_current (j n v cols) : preservesCurrent (.wider j n v cols) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  simp only [evalPlan,plan,lookup,← ty] at run
  rw [← ty] at check
  exact wider_lineage _ _ _ _ _ _ valid.keys.1 valid.good typed.1 check run

theorem derive_current (j xs) : preservesCurrent (.derive j xs) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  simp only [evalPlan,plan,lookup] at run
  rw [← ty] at check
  exact derive_lineage _ _ _ _ _ _ valid.good (mapped_size run) check

theorem join_current (kind a b ns) : preservesCurrent (.join kind a b ns) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,ha,check⟩ := ok_bind check
  obtain ⟨_,hb,check⟩ := ok_bind check
  obtain ⟨_,pa,rfl,ta,xa,va⟩ := parents a _ ha
  obtain ⟨_,pb,rfl,tb,xb,vb⟩ := parents b _ hb
  simp only [evalPlan,pa,pb,xa,xb,← ta,← tb] at run
  rw [← ta,← tb] at check
  cases run
  exact join_lineage _ _ _ _ _ va.keys vb.keys va.good vb.good check typed.1

theorem union_current (a b) : preservesCurrent (.union a b) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨tx,ha,check⟩ := ok_bind check
  obtain ⟨ty,hb,check⟩ := ok_bind check
  obtain ⟨_,names,check⟩ := ok_bind check
  obtain ⟨ufs,fields,check⟩ := ok_bind check
  cases check
  obtain ⟨_,pa,rfl,ta,xa,va⟩ := parents a _ ha
  obtain ⟨_,pb,rfl,tb,xb,vb⟩ := parents b _ hb
  simp only [evalPlan,xa,xb] at run
  cases run
  simp only [require,beq_iff_eq] at names
  split at names <;> try contradiction
  rename_i sameNames
  apply canonicalize_current
  intro f hf active
  obtain ⟨⟨x,y⟩,hxy,huf⟩ := mapped_ok fields f hf
  unfold unionField at huf
  obtain ⟨_,_,huf⟩ := ok_bind huf
  cases huf
  dsimp only at active ⊢
  split at active
  · rename_i keep
    rw [ite_eq_left keep]
    simp only [Bool.and_eq_true,beq_iff_eq] at keep
    obtain ⟨⟨curx,cury⟩,disj⟩ := keep
    have hxmem : x ∈ (prior a).ty.fields := ta ▸ (List.of_mem_zip hxy).1
    have hymem : y ∈ (prior b).ty.fields := tb ▸ (List.of_mem_zip hxy).2
    rw [← ta,← tb] at sameNames hxy
    have sameName : x.name = y.name := by
      obtain ⟨k,hk,eqxy⟩ := List.getElem_of_mem hxy
      simp only [List.getElem_zip] at eqxy
      have hlen : (prior a).ty.fields.length = (prior b).ty.fields.length := by
        simpa [TableTy.names] using congrArg List.length sameNames
      have hkx : k < (prior a).ty.fields.length := by simp only [List.length_zip] at hk; omega
      have hky : k < (prior b).ty.fields.length := by simp only [List.length_zip] at hk; omega
      have hn := congrArg (fun l => l[k]?) sameNames
      simp only [TableTy.names,List.getElem?_map,List.getElem?_eq_getElem hkx,List.getElem?_eq_getElem hky,Option.map_some,Option.some.injEq] at hn
      have hx_eq : (prior a).ty.fields[k]'hkx = x := congrArg Prod.fst eqxy
      have hy_eq : (prior b).ty.fields[k]'hky = y := congrArg Prod.snd eqxy
      rw [← hx_eq,← hy_eq]
      exact hn
    have cx := field_current va.keys.1 va.good hxmem curx
    have cy := field_current vb.keys.1 vb.good hymem cury
    have size : ((prior a).rows ++ (prior b).rows).length =
        ((prior a).rows.zipIdx.map ((prior a).deps x.name) ++
         (prior b).rows.zipIdx.map ((prior b).deps x.name)).length := by simp
    simp only [planDeps]
    apply reindex_carries size
    refine ⟨?_,?_⟩
    · intro lin hlin u hu
      rcases List.mem_append.mp hlin with hl|hr
      · obtain ⟨rx,hrx,rfl⟩ := List.mem_map.mp hl
        obtain ⟨o,ho,eq⟩ := cx.1 rx hrx u hu
        exact ⟨o,mem_orderedOrigins.mpr (List.mem_append_left _ ho),eq⟩
      · obtain ⟨ry,hry,rfl⟩ := List.mem_map.mp hr
        rw [sameName] at hu
        obtain ⟨o,ho,eq⟩ := cy.1 ry hry u hu
        exact ⟨{o with stream := o.stream + nextStream (prior a).ty},
          mem_orderedOrigins.mpr (List.mem_append_right _ (mem_shiftOrigins.mpr ⟨o,ho,by rw [ta]⟩)),eq⟩
    · intro u
      rw [multiplicity,List.map_append,List.sum_append]
      change multiplicity u id ((prior a).rows.zipIdx.map ((prior a).deps x.name)) +
        multiplicity u id ((prior b).rows.zipIdx.map ((prior b).deps x.name)) ≤ 1
      have ma : multiplicity u id ((prior a).rows.zipIdx.map ((prior a).deps x.name)) =
          multiplicity u ((prior a).deps x.name) (prior a).rows.zipIdx := by
        simp [multiplicity,List.map_map,Function.comp_def]
      have mb : multiplicity u id ((prior b).rows.zipIdx.map ((prior b).deps x.name)) =
          multiplicity u ((prior b).deps y.name) (prior b).rows.zipIdx := by
        simp [multiplicity,List.map_map,Function.comp_def,sameName]
      rw [ma,mb]
      by_cases inA : ∃ o ∈ x.grain.origins, o.plan = u.domain
      · obtain ⟨ox,hox,eqx⟩ := inA
        have zeroB : multiplicity u ((prior b).deps y.name) (prior b).rows.zipIdx = 0 := by
          unfold multiplicity
          have z : ∀ r ∈ (prior b).rows.zipIdx, ((prior b).deps y.name r).count u = 0 := by
            intro r hr
            apply List.count_eq_zero_of_not_mem
            intro hu
            obtain ⟨oy,hoy,eqy⟩ := cy.1 r hr u hu
            exact disjointPlans_iff.mp disj ox hox oy hoy (eqx.trans eqy.symm)
          rw [List.map_congr_left (g := fun _ => 0) z,sum_const,Nat.mul_zero]
        rw [zeroB,Nat.add_zero]
        exact cx.2 u
      · have zeroA : multiplicity u ((prior a).deps x.name) (prior a).rows.zipIdx = 0 := by
          unfold multiplicity
          have z : ∀ r ∈ (prior a).rows.zipIdx, ((prior a).deps x.name r).count u = 0 := by
            intro r hr
            apply List.count_eq_zero_of_not_mem
            intro hu
            exact inA (cx.1 r hr u hu)
          rw [List.map_congr_left (g := fun _ => 0) z,sum_const,Nat.mul_zero]
        rw [zeroA,Nat.zero_add]
        exact cy.2 u
  · exact False.elim (fan_inactive _ active)

theorem longer_current (j cols n v) : preservesCurrent (.longer j cols n v) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents typed check _
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,_,rfl,ty,_,_⟩ := parents j _ h
  unfold longerType at check
  split at check <;> try contradiction
  obtain ⟨first,_,check⟩ := ok_bind check
  obtain ⟨stacked,_,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  have nonadd (g : ColGrain) (hg : g.risk = .nonAdditive) (fs : List Field) :
      (fs.foldl (fun a f => a.merge f.grain) g).risk = .nonAdditive := by
    induction fs generalizing g with
    | nil => exact hg
    | cons f fs ih =>
      apply ih
      simp [ColGrain.merge,hg,worst]
  apply retained_current
  intro f hf active
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact False.elim (fan_inactive _ active)
  · rcases List.mem_cons.mp h with rfl|h
    · simp only [planDeps,longerDeps,beq_self_eq_true,ite_true]
      exact fresh_table_carries _ _ _ _
    · cases List.mem_singleton.mp h
      have bad := nonadd {first.grain with risk := .nonAdditive} rfl stacked
      exact False.elim (Risk.noConfusion (bad.symm.trans active))

theorem through_current {b : AnnotatedBag} {ys : Rows} (typed : typedBag b.ty b.rows) (good : b.good)
    (size : ys.length = b.rows.length) {f} (mem : f ∈ b.ty.fields) (active : f.grain.risk = .current) :
    carries f.grain ys.zipIdx (through b.rows.zipIdx b.deps f.name) :=
  reindex_carries (by simpa using size) (field_current typed good mem active)

theorem select_current (j ns) : preservesCurrent (.select j ns) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨fs,found,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup] at run
  cases run
  apply retained_current
  intro f hf active
  have hit := (lookup_all _ _ _ found).2 f hf
  unfold TableTy.lookup at hit
  split at hit <;> try contradiction
  rename_i eq
  cases hit
  exact through_current valid.keys.1 valid.good (by simp) (List.mem_of_find?_eq_some eq) active

theorem drop_current (j ns) : preservesCurrent (.drop j ns) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup] at run
  cases run
  apply retained_current
  intro f hf active
  exact through_current valid.keys.1 valid.good (by simp) (List.mem_filter.mp hf).1 active

end DanaCore

namespace DanaCore

theorem window_current (j ns os ws) : preservesCurrent (.window j ns os ws) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents typed check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  unfold windowType at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup] at run
  change windowRows q.ty ns os ws (prior j).rows = .ok ys at run
  unfold windowRows at run
  obtain ⟨_,_,run⟩ := ok_bind run
  have unique := typed.1
  simp [TableTy.names,windowField,Function.comp_def] at unique
  apply current_of_members
  intro f hf active
  rcases List.mem_append.mp hf with mem|mem
  · have absent : f.name ∉ ws.map Prod.fst := fun h =>
      (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mem) _ h rfl
    simp only [planDeps,no_named absent]
    exact through_current valid.keys.1 valid.good (by simpa using mapped_size run) mem active
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp mem
    contradiction

theorem redact_current (j ns) : preservesCurrent (.redact j ns) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  rw [← ty] at check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  simp only [evalPlan,plan,lookup] at run
  cases run
  apply retained_current
  intro f hf active
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  by_cases h : ns.contains x.name = true
  · simp only [h,ite_true,planDeps]
    exact fresh_table_carries _ _ _ _
  · simp only [h,planDeps,Bool.false_eq_true,ite_false] at active ⊢
    apply through_current valid.keys.1 valid.good _ hx active; simp

theorem pseudo_current (j n key version) : preservesCurrent (.pseudonymize j n key version) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨a,plan,eq,ty,lookup,valid⟩ := parents j _ (prior_found h).1
  rw [(prior_found h).2] at plan
  cases plan
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  simp only [evalPlan,(prior_found h).2,lookup] at run
  apply retained_current
  intro f hf active
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  rw [← ty] at hx
  unfold pseudoField at active ⊢
  split at active <;> rename_i cond <;> simp only [cond,ite_true] <;>
    exact through_current valid.keys.1 valid.good (mapped_size run) hx active

theorem selected_current {p i t op inputs bags perms macs ys j prior a}
    (parents : lineageParents p inputs i bags prior) (h : priorTy p i j = .ok a)
    (parent : simpleSelection op = some j)
    (deps : planDeps p i op perms prior =
      through (selectedIndices i op (prior j).ty (prior j).rows perms) (prior j).deps)
    (run : evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys)
    (same : ∀ f ∈ t.fields, ∃ x ∈ a.fields, f.name = x.name ∧ f.grain = x.grain) :
    currentFields t.fields ys (planDeps p i op perms prior) := by
  obtain ⟨q,plan,rfl,ty,lookup,valid⟩ := parents j _ h
  obtain ⟨sub,eq⟩ := exact_selection parent plan lookup run
  rw [← ty] at sub eq same
  rw [deps]
  apply current_of_members
  intro f hf active
  obtain ⟨x,hx,name,grain⟩ := same f hf
  rw [name,grain]
  rw [grain] at active
  exact reindex_carries (by simpa using (congrArg List.length eq).symm)
    (selection_carries (field_current valid.keys.1 valid.good hx active) sub)

theorem where_current (j e) : preservesCurrent (.where j e) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact selected_current parents h rfl rfl run (fun f hf => ⟨f,hf,rfl,rfl⟩)

theorem sort_current (j os) : preservesCurrent (.sort j os) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact selected_current parents h rfl rfl run (fun f hf => ⟨f,hf,rfl,rfl⟩)

theorem limit_current (j n) : preservesCurrent (.limit j n) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw] at check
  obtain ⟨_,h,check⟩ := ok_bind check
  cases check
  exact selected_current parents h rfl rfl run (fun f hf => ⟨f,hf,rfl,rfl⟩)

theorem shuffle_current (j) : preservesCurrent (.shuffle j) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  exact selected_current parents (prior_found h).1 rfl rfl run (fun f hf => ⟨f,hf,rfl,rfl⟩)

theorem declassify_current (j n reason) : preservesCurrent (.declassify j n reason) := by
  intro p i ctx t inputs bags perms macs ys prior _ parents _ check run
  simp only [inferRaw,releaseType,releasePoint] at check
  cases h : (p.plans.take i)[j]? <;> rw [h] at check
  · cases check
  obtain ⟨_,_,check⟩ := ok_bind check
  split at check <;> try contradiction
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases authorized_type check
  apply selected_current parents (prior_found h).1 rfl rfl run
  intro f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
  exact ⟨x,hx,by split <;> rfl,by split <;> rfl⟩

end DanaCore
