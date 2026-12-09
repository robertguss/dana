import DanaCore.StreamJoin

namespace DanaCore

theorem anchor_rule (op) : preservesAnchor op := by
  cases op
  case «where» => apply where_anchor
  case select => apply select_anchor
  case drop => apply drop_anchor
  case rename => apply rename_anchor
  case derive => apply derive_anchor
  case sort => apply sort_anchor
  case limit => apply limit_anchor
  case distinct => apply distinct_anchor
  case dedupe => apply dedupe_anchor
  case join => apply join_anchor
  case window => apply window_anchor
  case longer => apply longer_anchor
  case redact => apply redact_anchor
  case pseudonymize => apply pseudo_anchor
  case shuffle => apply shuffle_anchor
  case declassify => apply declassify_anchor
  all_goals intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next; contradiction

theorem current_rule (op) (other : ∀ j arm, op ≠ .read j arm) : preservesCurrent op := by
  cases op
  case read => exact False.elim (other _ _ rfl)
  case «where» => apply where_current
  case select => apply select_current
  case drop => apply drop_current
  case rename => apply rename_current
  case derive => apply derive_current
  case sort => apply sort_current
  case limit => apply limit_current
  case distinct => apply distinct_current
  case dedupe => apply dedupe_current
  case join => apply join_current
  case union => apply union_current
  case summarize => apply summary_current
  case window => apply window_current
  case wider => apply wider_current
  case longer => apply longer_current
  case redact => apply redact_current
  case pseudonymize => apply pseudo_current
  case groups => apply groups_current
  case cells => apply cells_current
  case shuffle => apply shuffle_current
  case declassify => apply declassify_current

theorem transfer {p i ctx q inputs bags perms macs rows prior}
    (checked : check p ctx = .ok ()) (plan : p.plans[i]? = some q)
    (parents : lineageParents p inputs i bags prior) (keys : keyBag q.ty rows)
    (inferred : inferPlan p i q.op ctx = .ok q.ty)
    (run : evalPlan p i q inputs bags perms macs = .ok rows) :
    ValidBag p inputs i ⟨q.ty,rows,planDeps p i q.op perms prior⟩ := by
  obtain ⟨t,op⟩ := q
  dsimp only at inferred keys ⊢
  obtain ⟨_,u,raw,eq⟩ := inferred_raw inferred
  have same : evalPlan p i ⟨u,op⟩ inputs bags perms macs = .ok rows :=
    (eval_fields (q := ⟨t,op⟩) (t := u) eq.symm).trans run
  have typed : typedBag u rows := by
    simpa only [typedBag,rowConforms,TableTy.names,eq] using keys.1
  have stream : ∃ S, streamSpec p inputs i ⟨t,rows,planDeps p i op perms prior⟩ S := by
    by_cases read : ∃ j arm, op = .read j arm
    · obtain ⟨j,arm,rfl⟩ := read
      cases h : p.sources[j]? with
      | none => simp [inferRaw,h] at raw
      | some s => exact read_stream checked plan h inferred run
    · obtain ⟨S,spec⟩ := stream_rule op (fun j arm h => read ⟨j,arm,h⟩) _ _ _ _ _ _ _ _ _ _ _
        checked plan eq parents typed raw same
      exact ⟨S,streamSpec_eq_fields eq spec⟩
  obtain ⟨S,spec⟩ := stream
  have cur : currentFields t.fields rows (planDeps p i op perms prior) := by
    by_cases read : ∃ j arm, op = .read j arm
    · obtain ⟨j,arm,rfl⟩ := read
      cases h : p.sources[j]? with
      | none => simp [inferRaw,h] at raw
      | some s =>
        apply current_of_members
        exact fun f hf _ => read_lineage checked plan h inferred rows f hf
    · rw [eq]
      exact current_rule op (fun j arm h => read ⟨j,arm,h⟩) _ _ _ _ _ _ _ _ _ _ checked parents typed raw same
  refine ⟨⟨_,plan,rfl⟩,keys,⟨cur,streamSpec_aligned spec⟩,⟨S,spec⟩,?_⟩
  intro d fuel n key origKey path
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    obtain ⟨keep,⟨f,found,_⟩,edge⟩ := path_info plan path
    dsimp only at keep found edge
    rcases edge with ⟨j,rfl,introEq,rfl⟩|⟨a,b,rfl,_,_,pathA,pathB⟩|⟨j,m,k,next,_,path⟩
    · have eqd : i = d := Option.some.inj ((read_intro_eq checked plan).symm.trans introEq)
      subst eqd
      simp only [evalPlan] at run
      cases hj : inputs[j]? with
      | none => rw [hj] at run; cases run
      | some pair =>
        rw [hj] at run; cases run
        simp only [beq_self_eq_true,↓reduceIte]
        have hread : readSourceRows p inputs i = some (t, pair.1) := by
          simp [readSourceRows,plan,hj]
        simp only [planDeps,introEq,Option.getD_some]
        exact read_anchor hread
    · have names : t.names = u.names := congrArg (List.map Field.name) eq
      have h := union_anchor parents raw same pathA pathB
      exact ⟨h.source,h.single,by simpa only [names] using h.bound⟩
    · have mem : n ∈ t.names := List.mem_map.mpr ⟨f,List.mem_of_find?_eq_some found,
        by have e := List.find?_some found; simpa using e⟩
      have names : t.names = u.names := congrArg (List.map Field.name) eq
      rw [names] at mem keep
      have h := anchor_rule op _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parents typed raw same mem keep next path
      exact ⟨h.source,h.single,by simpa only [names] using h.bound⟩

end DanaCore
