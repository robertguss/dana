import DanaCore.Failures

namespace DanaCore

theorem fixture_row (fs : List Field) (es : List Expr)
    (size : es.length = fs.length)
    (valid : ∀ e f, (e,f) ∈ es.zip fs → validExpr [] e ∧ e.ty.base = f.ty.base ∧
      (e.ty.nullable = false ∨ f.ty.nullable = true)) :
    safeResult (aligned fs) ((es.zip fs).mapM fun (e,f) => do return ⟨f.ty,(← evalExpr [] e).payload⟩) := by
  induction es generalizing fs with
  | nil => cases fs <;> simp at size; exact ⟨rfl,by simp⟩
  | cons e es ih =>
    cases fs with
    | nil => simp at size
    | cons f fs =>
      obtain ⟨check,base,nullable⟩ := valid e f List.mem_cons_self
      have head := expression_sound [] [] (by simp [bindings]) e check
      rw [List.zip_cons_cons,List.mapM_cons]
      cases h : evalExpr [] e with
      | error code =>
        rw [h] at head
        simp only [h]
        exact head
      | ok v =>
        have typed := safe_value head h
        have payload := widen typed.2 base (by grind)
        simp only [h]
        refine safeBind (P := fun x => valueAt f.ty x) (show valueAt f.ty ⟨f.ty,v.payload⟩ from ⟨rfl,payload⟩) ?_
        intro x hx
        refine safeBind (ih _ (by simpa using size) (fun a b m => valid a b (List.mem_cons_of_mem _ m))) ?_
        exact fun _ tail => aligned_cons.mpr ⟨hx,tail⟩

theorem fixture_table (t rows) (checked : validTable t rows) :
    safeResult (fun xs => ∀ x ∈ xs, rowConforms t x) (fixtureTable t rows) := by
  unfold fixtureTable
  induction rows with
  | nil => exact fun _ h => False.elim (by contradiction)
  | cons r rs ih =>
    simp [validTable] at checked
    rw [List.mapM_cons]
    refine safeBind (fixture_row _ _ checked.1.1 (by simpa [and_assoc] using checked.1.2)) ?_
    intro x hx
    refine safeBind (ih (by simpa [validTable] using checked.2)) ?_
    intro xs tail
    change ∀ y ∈ x::xs, rowConforms t y
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact hx
    · exact tail y h

def successfulSchema (p : Program) (bags : List (Nat × Rows)) (intents : List Intent) (tests : List Bool) :=
  bags.map Prod.fst = List.range p.plans.length ∧
  (∀ pair ∈ bags, ∃ q, p.plans[pair.1]? = some q ∧ typedBag q.ty pair.2) ∧
  (∀ x ∈ intents, intentSchema p x) ∧ tests = p.tests.map (fun _ => true)

theorem execution_schema (r sources output events intents tests)
    (checked : check r.program (some r.context) = .ok ())
    (count : r.tests.length = r.program.tests.length)
    (prepared : prepareSources r.program r.context r.live = some sources)
    (success : (execute r).result = .ok output events intents tests) :
    successfulSchema r.program output intents tests := by
  simp only [execute,checked,count,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,prepared,finish,materialize] at success
  cases g : gather r.program.sources sources bottom with
  | error pair => cases pair; simp [evaluatedPrefix,g,Except.map] at success
  | ok pair =>
    obtain ⟨inputs,l⟩ := pair
    have contract := live_progress _ _ _ _ checked prepared g
    generalize evaluatedPrefix r sources = run at *
    obtain ⟨bags,status⟩ := run
    cases status with
    | error pair => cases pair; cases success
    | ok next =>
      have size : bags.size = r.program.plans.length := by simpa [prefixContract] using contract.2.1
      simp only [Except.map] at success
      split at success <;> try contradiction
      rename_i stagedOk
      split at success <;> try contradiction
      cases success
      refine ⟨?_,?_,?_,rfl⟩
      · simp [Function.comp_def,List.range_eq_range',size]
      · intro pair mem
        obtain ⟨⟨rows,i⟩,hm,rfl⟩ := List.mem_map.mp mem
        have h : bags[i]? = some rows := by
          simpa using (List.mem_zipIdx_iff_le_and_getElem?_sub.mp hm).2
        exact contract.1 _ _ h
      · intro x mem
        obtain ⟨j,s,rows,found,_,lookup,made⟩ := staged stagedOk x mem
        simp only [Nat.zero_add] at made
        exact checked_intent checked contract.1 found lookup made

theorem schema_soundness (r : Request) (sources : List SourceResult)
    (checked : check r.program (some r.context) = .ok ())
    (count : r.tests.length = r.program.tests.length)
    (prepared : prepareSources r.program r.context r.live = some sources) :
    (match (execute r).result with
     | .ok bags _ intents tests => successfulSchema r.program bags intents tests
     | .error e d => rejection r sources e d) ∧
    typedBags r.program (evaluatedPrefix r sources).bags ∧
    (∀ inputs l, gather r.program.sources sources bottom = .ok (inputs,l) →
      prefixContract r inputs.toArray 0 r.program.plans l (evaluatedPrefix r sources)) ∧
    (∀ t env inputs, (testSources r.context t 0 r.program.sources env.inputs bottom).2.2 = .ok inputs →
      typedBags r.program (testPrefix r.program env inputs.toArray (reachable r.program t)
        r.program.plans #[] (testSources r.context t 0 r.program.sources env.inputs bottom).2.1).bags) ∧
    (∀ t rows, validTable t rows → safeResult (fun xs => ∀ x ∈ xs, rowConforms t x) (fixtureTable t rows)) ∧
    (∀ fs row, bindings fs row → ∀ e, validExpr fs e → safeResult (valueAt e.ty) (evalExpr row e)) := by
  refine ⟨?_,live_prefix_schema _ _ checked prepared,fun _ _ => live_progress _ _ _ _ checked prepared,
    fun _ _ _ => offline_schema _ _ _ _ _ _ checked,fixture_table,expression_sound⟩
  split
  · exact execution_schema _ _ _ _ _ _ checked count prepared (by assumption)
  · exact failure_sound _ _ _ _ checked count prepared (by assumption)

end DanaCore
