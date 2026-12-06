import DanaCore.Progress

namespace DanaCore

def primitiveFault (p : Program) (i : Nat) (op : Op) (bags : Array Rows)
    (perms : List Permutation) (macs : List MacEntry) : Prop :=
  match op with
  | .shuffle j => ∃ rows, bags[j]? = some rows ∧
      ¬∃ perm, perms.filter (fun (k,n,_) => k == i && n == rows.length) = [(i,rows.length,perm)] ∧
        perm.mergeSort = List.range rows.length
  | .pseudonymize j n key version => ∃ q rows r v,
      p.plans[j]? = some q ∧ bags[j]? = some rows ∧ r ∈ rows ∧ (n,v) ∈ q.ty.names.zip r ∧
      (macs.filter (fun m => m.key == key && m.version == version && m.field == n && m.value == v)).length ≠ 1
  | _ => False

def planFailure (p : Program) (i : Nat) (op : Op) (bags : Array Rows)
    (perms : List Permutation) (macs : List MacEntry) (e : Code) :=
  e = .arithmetic ∨ e = .validation ∨
  (e = .pivot ∧ ∃ j n v cs, op = .wider j n v cs) ∨
  (e = .invalid ∧ primitiveFault p i op bags perms macs)

theorem scalar_failure {x : Except Code α} {e p i op bags perms macs}
    (safe : scalarErrors x) (failed : x = .error e) : planFailure p i op bags perms macs e := by
  rw [failed] at safe
  rcases (show e = .arithmetic ∨ e = .validation from safe) with h|h
  · exact .inl h
  · exact .inr (.inl h)

theorem wider_error {t n v cs xs out e} (check : widerType t n v cs = .ok out)
    (failed : wider t n v cs xs = .error e) : e = .pivot := by
  unfold widerType at check
  obtain ⟨_,_,check⟩ := ok_bind check
  obtain ⟨_,lookup,_⟩ := ok_bind check
  unfold wider at failed
  rw [lookup] at failed
  cases err : validatePivot t n (t.names.filter fun x => x != n && x != v) cs xs [] <;>
    simp only [err] at failed <;> cases failed
  exact pivot_error _ _ _ _ _ _ _ err

theorem plan_progress (p ctx i op t inputs bags perms macs e)
    (checked : check p ctx = .ok ()) (count : inputs.size = p.sources.length)
    (prior : typedParents p i bags) (inferred : inferRaw p i op ctx = .ok t)
    (failed : evalPlan p i ⟨t,op⟩ inputs bags perms macs = .error e) :
    planFailure p i op bags perms macs e := by
  cases op <;> simp only [inferRaw] at inferred
  case read j arm =>
    split at inferred <;> try contradiction
    rename_i src
    have lt := (List.getElem?_eq_some_iff.mp src).choose
    have bound : j < inputs.size := by omega
    simp only [evalPlan,Array.getElem?_eq_getElem bound] at failed
    cases h : inputs[j] <;> rw [h] at failed <;> cases failed
  case groups j k person mode =>
    simp only [releaseType,releasePoint] at inferred
    cases h : (p.plans.take i)[j]? <;> rw [h] at inferred
    · cases inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    exact scalar_failure (suppression_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked prior h inferred) failed
  case cells j k person cols =>
    simp only [releaseType,releasePoint] at inferred
    cases h : (p.plans.take i)[j]? <;> rw [h] at inferred
    · cases inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    exact scalar_failure (suppression_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked prior h inferred) failed
  case shuffle j =>
    simp only [releaseType,releasePoint] at inferred
    cases h : (p.plans.take i)[j]? <;> rw [h] at inferred
    · cases inferred
    obtain ⟨_,rows,_,_,hx,_⟩ := prior _ _ (prior_found h).1
    simp only [evalPlan,hx] at failed
    change shuffleRows i rows perms = .error e at failed
    have code : e = .invalid := by
      unfold shuffleRows at failed
      repeat split at failed
      all_goals cases failed <;> rfl
    refine .inr (.inr (.inr ⟨code,rows,hx,?_⟩))
    rintro ⟨perm,lookup,valid⟩
    simp [shuffleRows,lookup,valid] at failed
  case declassify j n reason =>
    simp only [releaseType,releasePoint] at inferred
    cases h : (p.plans.take i)[j]? <;> rw [h] at inferred
    · cases inferred
    obtain ⟨_,_,_,_,hx,_⟩ := prior _ _ (prior_found h).1
    simp only [evalPlan,hx] at failed
    cases failed
  case pseudonymize j n key version =>
    simp only [releaseType,releasePoint] at inferred
    cases h : (p.plans.take i)[j]? <;> rw [h] at inferred
    · cases inferred
    obtain ⟨q,rows,hq,_,hx,_⟩ := prior _ _ (prior_found h).1
    simp only [evalPlan,hq,hx] at failed
    obtain ⟨r,hr,err⟩ := map_error failed
    obtain ⟨⟨name,v⟩,mem,err⟩ := map_error err
    by_cases same : name = n
    · subst name
      simp [pseudonymCell] at err
      split at err <;> try contradiction
      rename_i missing
      cases err
      refine .inr (.inr (.inr ⟨rfl,q,rows,r,v,hq,hx,hr,mem,?_⟩))
      intro len
      obtain ⟨m,eq⟩ := List.length_eq_one_iff.mp len
      exact missing m eq
    · simp [pseudonymCell,same] at err; cases err
  all_goals
    obtain ⟨a,ha,inferred⟩ := ok_bind inferred
    obtain ⟨q,xs,hq,rfl,hx,typed⟩ := prior _ _ ha
    simp only [evalPlan,hq,hx] at failed
    try cases failed
  case join =>
    obtain ⟨_,hb,_⟩ := ok_bind inferred
    obtain ⟨_,_,hq',_,hx',_⟩ := prior _ _ hb
    rw [hq',hx'] at failed
    cases failed
  case union =>
    obtain ⟨_,hb,_⟩ := ok_bind inferred
    obtain ⟨_,_,_,_,hx',_⟩ := prior _ _ hb
    rw [hx'] at failed
    cases failed
  case «where» =>
    obtain ⟨_,valid,_⟩ := ok_bind inferred
    simp [require] at valid
    exact scalar_failure (filter_progress _ _ _ typed valid.1) failed
  case derive =>
    unfold deriveType at inferred
    obtain ⟨_,valid,_⟩ := ok_bind inferred
    simp [require] at valid
    obtain ⟨x,mem,err⟩ := map_error failed
    apply scalar_failure _ err
    refine thenSafe (safeMap ?_) (fun _ _ => True.intro)
    rintro ⟨n,expr⟩ hm
    exact safeBind (row_expression (typed.2 x mem) (valid.2.2 n expr hm)) (fun _ _ => True.intro)
  case summarize =>
    unfold summaryType at inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    obtain ⟨_,valid,_⟩ := ok_bind inferred
    simp [require] at valid
    exact scalar_failure (summary_progress _ _ _ _ typed (fun x h => valid _ _ h)) failed
  case window =>
    unfold windowType at inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    obtain ⟨_,_,inferred⟩ := ok_bind inferred
    obtain ⟨_,valid,_⟩ := ok_bind inferred
    simp [require] at valid
    exact scalar_failure (window_progress _ _ _ _ _ typed (fun x h => valid _ _ h)) failed
  case wider =>
    exact .inr (.inr (.inl ⟨wider_error inferred failed,_,_,_,_,rfl⟩))

end DanaCore
