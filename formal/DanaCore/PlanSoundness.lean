import DanaCore.ReadSoundness
import DanaCore.Selection

namespace DanaCore

def typedBag (t : TableTy) (xs : Rows) :=
  t.names.Nodup ∧ ∀ x ∈ xs, rowConforms t x

theorem inferred_raw {p i op ctx t} (ok : inferPlan p i op ctx = .ok t) :
    t.names.Nodup ∧ ∃ u, inferRaw p i op ctx = .ok u ∧ t.fields = u.fields := by
  unfold inferPlan at ok
  obtain ⟨u,h,ok⟩ := ok_bind ok
  obtain ⟨_,valid,ok⟩ := ok_bind ok
  cases ok
  simp [require] at valid
  exact ⟨valid.2.2, u,h,rfl⟩

def typedParents (p : Program) (i : Nat) (bags : Array Rows) :=
  ∀ j t, priorTy p i j = .ok t →
    ∃ q xs, p.plans[j]? = some q ∧ q.ty = t ∧ bags[j]? = some xs ∧ typedBag t xs

theorem parents_typed {p i bags} (size : bags.size = i)
    (prior : bagsSatisfy p bags (fun _ q => typedBag q.ty)) : typedParents p i bags := by
  intro j t h
  unfold priorTy at h
  rw [List.getElem?_take] at h
  split at h <;> try contradiction
  rename_i lt
  split at lt <;> try contradiction
  have bound : j < bags.size := by omega
  have lookup := Array.getElem?_eq_getElem bound
  obtain ⟨q,found,typed⟩ := prior j _ lookup
  rw [found] at lt
  cases lt
  cases h
  exact ⟨_,_,found,rfl,lookup,typed⟩

def preservesSchema (op : Op) :=
  ∀ p i ctx t inputs bags perms macs ys,
    typedParents p i bags →
    inferRaw p i op ctx = .ok t →
    evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys →
    ∀ y ∈ ys, rowConforms t y

theorem join_preserves (k a b ns) : preservesSchema (.join k a b ns) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨x,hx,check⟩ := ok_bind check
  obtain ⟨y,hy,check⟩ := ok_bind check
  obtain ⟨u,xs,hu,rfl,hxs,_,tx⟩ := prior a _ hx
  obtain ⟨v,zs,hv,rfl,hzs,unique,tz⟩ := prior b _ hy
  simp only [evalPlan,hu,hv,hxs,hzs] at run
  cases run
  exact join_schema _ _ _ _ _ _ _ check unique tx tz

theorem selected_typed {xs ys : Rows} {a b : TableTy} (sel : selected xs ys)
    (typed : typedBag a xs) (types : b.fields.map Field.ty = a.fields.map Field.ty) :
    ∀ y ∈ ys, rowConforms b y := by
  obtain ⟨zs,sub,perm⟩ := sel
  intro y hy
  exact aligned_relabel (typed.2 y (sub.subset (perm.mem_iff.mpr hy))) types

theorem selection_schema (op j) (parent : selectionParent op = some j)
    (fields : ∀ p i ctx t, inferRaw p i op ctx = .ok t →
      ∃ a, priorTy p i j = .ok a ∧ t.fields.map Field.ty = a.fields.map Field.ty) :
    preservesSchema op := by
  intro p i ctx t inputs bags perms macs ys prior check run
  obtain ⟨a,h,types⟩ := fields p i ctx t check
  obtain ⟨_,xs,_,_,lookup,typed⟩ := prior j a h
  exact selected_typed (evaluated_selection _ _ _ _ _ _ _ _ _ _ _ parent lookup run) typed types

theorem filter_preserves (j e) : preservesSchema (.where j e) := by
  apply selection_schema _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact ⟨a,h,rfl⟩

theorem limit_preserves (j n) : preservesSchema (.limit j n) := by
  apply selection_schema _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  cases check
  exact ⟨a,h,rfl⟩

theorem sort_preserves (j os) : preservesSchema (.sort j os) := by
  apply selection_schema _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact ⟨a,h,rfl⟩

end DanaCore

namespace DanaCore

theorem eval_fields {p i q t inputs bags perms macs} (fields : t.fields = q.ty.fields) :
    evalPlan p i ⟨t,q.op⟩ inputs bags perms macs = evalPlan p i q inputs bags perms macs := by
  obtain ⟨u,op⟩ := q
  cases t
  cases u
  simp only at fields
  subst_vars
  cases op <;> rfl

theorem schema_step {p i op ctx t inputs bags perms macs ys}
    (rule : preservesSchema op) (prior : typedParents p i bags)
    (check : inferPlan p i op ctx = .ok t)
    (run : evalPlan p i ⟨t,op⟩ inputs bags perms macs = .ok ys) : typedBag t ys := by
  obtain ⟨unique,u,h,fields⟩ := inferred_raw check
  have same : evalPlan p i ⟨u,op⟩ inputs bags perms macs =
      evalPlan p i ⟨t,op⟩ inputs bags perms macs :=
    eval_fields (q := ⟨t,op⟩) fields.symm
  refine ⟨unique,?_⟩
  unfold rowConforms
  rw [fields]
  exact rule _ _ _ _ _ _ _ _ _ prior h (same.trans run)

theorem rename_preserves (j pairs) : preservesSchema (.rename j pairs) := by
  apply selection_schema _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact ⟨a,h,by simp [Function.comp_def]⟩

theorem distinct_preserves (j) : preservesSchema (.distinct j) := by
  apply selection_schema _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  exact ⟨a,h,by simp; intros; split <;> rfl⟩

theorem dedupe_preserves (j ns) : preservesSchema (.dedupe j ns) := by
  apply selection_schema _ j rfl
  intro p i ctx t check
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  refine ⟨a,h,?_⟩
  rw [List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp_apply]
  split <;> rfl

theorem retain_names (t ns) : (retain t ns).names = t.names := by
  simp [retain,TableTy.names,Function.comp_def]

theorem retain_types (t ns) : (retain t ns).fields.map Field.ty = t.fields.map Field.ty := by
  simp [retain,Function.comp_def]

theorem select_preserves (j ns) : preservesSchema (.select j ns) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨fs,found,check⟩ := ok_bind check
  cases check
  obtain ⟨q,xs,hq,rfl,hx,_,typed⟩ := prior j a h
  simp only [evalPlan,hq,hx] at run
  cases run
  have names := (lookup_all _ _ _ found).1
  rw [retain_names]
  change ∀ r ∈ xs.map (project q.ty.names (fs.map Field.name)), _
  rw [names]
  exact selected_columns _ _ _ _ typed ⟨fs,found,retain_types _ _⟩

theorem drop_preserves (j ns) : preservesSchema (.drop j ns) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  obtain ⟨q,xs,hq,rfl,hx,unique,typed⟩ := prior j a h
  simp only [evalPlan,hq,hx] at run
  cases run
  rw [retain_names]
  intro y hy
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hy
  exact aligned_relabel (projection_sound q.ty x (q.ty.fields.filter fun f => !ns.contains f.name)
    (typed x mem) (fun f hf => unique_lookup q.ty unique f (List.mem_filter.mp hf).1)) (retain_types _ _)

end DanaCore

namespace DanaCore

theorem union_types (shift : Nat) (fs gs out : List Field) (len : fs.length = gs.length)
    (check : (fs.zip gs).mapM (unionField shift) = .ok out) :
    out.map Field.ty = fs.map Field.ty ∧ out.map Field.ty = gs.map Field.ty := by
  induction fs generalizing gs out with
  | nil =>
    cases gs <;> simp at len
    cases check
    simp
  | cons f fs ih =>
    cases gs with
    | nil => simp at len
    | cons g gs =>
      rw [List.zip_cons_cons,List.mapM_cons] at check
      obtain ⟨v,h,check⟩ := ok_bind check
      obtain ⟨vs,tail,check⟩ := ok_bind check
      cases check
      unfold unionField at h
      obtain ⟨_,eq,h⟩ := ok_bind h
      cases h
      simp [require] at eq
      obtain ⟨l,r⟩ := ih _ _ (by simpa using len) tail
      simp only [List.map_cons,List.cons.injEq]
      exact ⟨⟨trivial,l⟩,eq,r⟩

theorem union_preserves (a b) : preservesSchema (.union a b) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨x,hx,check⟩ := ok_bind check
  obtain ⟨y,hy,check⟩ := ok_bind check
  obtain ⟨_,names,check⟩ := ok_bind check
  obtain ⟨_,fields,check⟩ := ok_bind check
  cases check
  simp [require] at names
  obtain ⟨l,r⟩ := union_types _ _ _ _ (by simpa [TableTy.names] using congrArg List.length names) fields
  obtain ⟨_,xs,_,_,hxs,_,tx⟩ := prior a _ hx
  obtain ⟨_,zs,_,_,hzs,_,tz⟩ := prior b _ hy
  simp only [evalPlan,hxs,hzs] at run
  cases run
  intro row mem
  rcases List.mem_append.mp mem with h|h
  · exact aligned_relabel (tx _ h) ((canonicalizeFields_types _).trans l)
  · exact aligned_relabel (tz _ h) ((canonicalizeFields_types _).trans r)

theorem redacted_fields (orig : List Origin) (ns : List String) (fs vs) (typed : aligned fs vs) :
    aligned (fs.map fun f => if ns.contains f.name then
      Field.mk f.name ⟨.text,false⟩ bottom ⟨.current,orig⟩ .raw else f)
      (((fs.map Field.name).zip vs).map fun (n,v) =>
        if ns.contains n then ⟨⟨.text,false⟩,.text "[REDACTED]"⟩ else v) := by
  induction fs generalizing vs with
  | nil => simp [aligned]
  | cons f fs ih =>
    cases vs with
    | nil => simp [aligned] at typed
    | cons v vs =>
      obtain ⟨head,tail⟩ := aligned_cons.mp typed
      apply aligned_cons.mpr
      refine ⟨?_,ih _ tail⟩
      by_cases h : f.name ∈ ns
      · simp [h,valueAt,conforms]
      · simpa [h] using head

theorem redact_preserves (j ns) : preservesSchema (.redact j ns) := by
  intro p i ctx t inputs bags perms macs ys prior check run
  simp only [inferRaw] at check
  obtain ⟨a,h,check⟩ := ok_bind check
  repeat obtain ⟨_,_,check⟩ := ok_bind check
  cases check
  obtain ⟨q,xs,hq,rfl,hx,_,typed⟩ := prior j a h
  simp only [evalPlan,hq,hx] at run
  cases run
  intro y hy
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hy
  exact aligned_relabel (redacted_fields (tableOrigins q.ty (readAncestors p i j) i) ns _ _ (typed x mem)) (retain_types _ _)

end DanaCore
