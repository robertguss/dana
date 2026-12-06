import DanaCore.CheckedRows

namespace DanaCore

inductive Built (r : Request) (inputs : Array (Rows × Rows)) : List Plan → Array Rows → Prop
  | start : Built r inputs [] #[]
  | step {done bags q rows} :
    Built r inputs done bags →
    evalPlan r.program bags.size q inputs bags r.live.permutations r.live.macs = .ok rows →
    Built r inputs (done ++ [q]) (bags.push rows)

theorem built_size {r inputs done bags} (h : Built r inputs done bags) :
    bags.size = done.length := by
  induction h with
  | start => rfl
  | step _ _ ih => simp [ih]

theorem prefix_built (r inputs remaining bags l done) (prior : Built r inputs done bags) :
    let run := runPlans r inputs remaining bags l
    ∃ accepted rest, remaining = accepted ++ rest ∧ Built r inputs (done ++ accepted) run.bags ∧
      match run.status,rest with
      | .ok _,[] => True
      | .error (e,_),q::_ =>
        evalPlan r.program run.bags.size q inputs run.bags r.live.permutations r.live.macs = .error e
      | _,_ => False := by
  induction remaining generalizing bags l done with
  | nil => exact ⟨[],[],rfl,by simpa [runPlans] using prior,True.intro⟩
  | cons q qs ih =>
    rw [runPlans]
    dsimp only
    split
    · rename_i failed
      exact ⟨[],q::qs,rfl,by simpa [runPlans] using prior,failed⟩
    · rename_i rows success
      obtain ⟨accepted,rest,eq,proof,status⟩ := ih _ (l.join q.ty.outcome) _ (.step prior success)
      exact ⟨q::accepted,rest,by simp [eq],by simpa using proof,status⟩

theorem built_lookup {r inputs done bags} (h : Built r inputs done bags) (i : Nat) (rows : Rows)
    (found : bags[i]? = some rows) :
    ∃ q prior, done[i]? = some q ∧ Built r inputs (done.take i) prior ∧ prior.size = i ∧
      evalPlan r.program i q inputs prior r.live.permutations r.live.macs = .ok rows := by
  induction h with
  | start => simp at found
  | @step done bags q ys before evaluated ih =>
    have size := built_size before
    by_cases lt : i < bags.size
    · rw [Array.getElem?_push_lt lt] at found
      obtain ⟨op,prior,lookup,built,len,ok⟩ := ih (by rwa [Array.getElem?_eq_getElem lt])
      have small : i < done.length := size ▸ lt
      exact ⟨op,prior,by rwa [List.getElem?_append_left small],
        by rwa [List.take_append_of_le_length (Nat.le_of_lt small)],len,ok⟩
    · have bound := (Array.getElem?_eq_some_iff.mp found).choose
      simp at bound
      have eq : i = bags.size := by omega
      subst i
      simp at found
      subst rows
      exact ⟨q,bags,by simp [size],by simpa [size] using before,rfl,evaluated⟩

end DanaCore

namespace DanaCore

theorem checked_derivation (r inputs l i rows)
    (checked : check r.program (some r.context) = .ok ())
    (found : (runPlans r inputs r.program.plans #[] l).bags[i]? = some rows) :
    ∃ q prior, r.program.plans[i]? = some q ∧ inferPlan r.program i q.op (some r.context) = .ok q.ty ∧
      Built r inputs (r.program.plans.take i) prior ∧ prior.size = i ∧
      evalPlan r.program i q inputs prior r.live.permutations r.live.macs = .ok rows := by
  obtain ⟨done,rest,eq,built,_⟩ := prefix_built r inputs r.program.plans #[] l [] .start
  obtain ⟨q,prior,lookup,proof,size,ok⟩ := built_lookup built i rows found
  simp only [List.nil_append] at lookup proof
  have lt := (List.getElem?_eq_some_iff.mp lookup).choose
  have source : r.program.plans[i]? = some q := by rw [eq,List.getElem?_append_left lt,lookup]
  have member : (q,i) ∈ r.program.plans.zipIdx := by
    simp [List.mem_zipIdx_iff_le_and_getElem?_sub,source]
  exact ⟨q,prior,source,(graph_checked checked).2 _ member,
    by rwa [eq,List.take_append_of_le_length (Nat.le_of_lt lt)],size,ok⟩

end DanaCore

namespace DanaCore

def bagsSatisfy (p : Program) (bags : Array Rows) (inv : Nat → Plan → Rows → Prop) :=
  ∀ (i : Nat) rows, bags[i]? = some rows → ∃ q, p.plans[i]? = some q ∧ inv i q rows

theorem graph_induction (r inputs l inv)
    (checked : check r.program (some r.context) = .ok ())
    (step : ∀ i q prior rows, r.program.plans[i]? = some q →
      inferPlan r.program i q.op (some r.context) = .ok q.ty →
      Built r inputs (r.program.plans.take i) prior → prior.size = i →
      bagsSatisfy r.program prior inv →
      evalPlan r.program i q inputs prior r.live.permutations r.live.macs = .ok rows →
      inv i q rows) :
    bagsSatisfy r.program (runPlans r inputs r.program.plans #[] l).bags inv := by
  obtain ⟨done,rest,eq,built,_⟩ := prefix_built r inputs r.program.plans #[] l [] .start
  simp only [List.nil_append] at built
  suffices ∀ ds bs, Built r inputs ds bs → ∀ tail, r.program.plans = ds ++ tail →
      bagsSatisfy r.program bs inv from this done _ built rest eq
  clear eq built
  intro ds bs h
  induction h with
  | start => simp [bagsSatisfy]
  | @step ds bs q rows before run ih =>
    intro tail eq
    have prior := ih (q::tail) (by simpa using eq)
    intro i xs found
    have size := built_size before
    by_cases lt : i < bs.size
    · rw [Array.getElem?_push_lt lt] at found
      exact prior i xs (by rwa [Array.getElem?_eq_getElem lt])
    have bound := (Array.getElem?_eq_some_iff.mp found).choose
    simp at bound
    have idx : i = bs.size := by omega
    subst i
    simp at found
    subst xs
    have lookup : r.program.plans[bs.size]? = some q := by simp [eq,size]
    have mem : (q,bs.size) ∈ r.program.plans.zipIdx := by
      simp [List.mem_zipIdx_iff_le_and_getElem?_sub,lookup]
    exact ⟨q,lookup,step _ _ _ _ lookup ((graph_checked checked).2 _ mem)
      (by simpa [eq,size] using before) rfl prior run⟩

end DanaCore
