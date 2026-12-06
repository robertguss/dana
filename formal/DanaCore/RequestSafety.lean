import DanaCore.Eval

namespace DanaCore

def lawfulQuery (mode : Pages) (keys : List String) (q : Query) : Prop :=
  match mode with
  | .single _ => q = []
  | .pageNumber p size _ _ cap => ∃ n, 1 ≤ n ∧ n ≤ cap ∧ q = numbered p size n
  | .cursor p _ _ _ => q = [] ∨ ∃ t, cleanToken t = true ∧ q = [(p,t)]
  | .linkHeader _ _ => ∀ pair ∈ q, pair.1 ∈ keys ∧ cleanToken pair.2 = true

def pageCap : Pages → Nat
  | .single _ => 1
  | .pageNumber _ _ _ _ n | .cursor _ _ _ n | .linkHeader _ n => n

theorem transition_lawful {h path keys n mode m q}
    (bound : n < pageCap mode)
    (ok : transition h path keys n mode m = .ok (some q)) :
    lawfulQuery mode keys q := by
  cases mode <;> cases m <;> simp [transition] at ok
  · rename_i b
    cases b <;> simp at ok
    subst q
    exact ⟨n+1,by omega,bound,rfl⟩
  · rename_i t
    cases t <;> simp at ok
    split at ok <;> simp_all [lawfulQuery]
    exact Or.inr ⟨_,by assumption,ok.symm⟩
  · rename_i t
    cases t <;> simp at ok
    split at ok <;> simp_all [lawfulQuery,List.all_eq_true]
    assumption

def lawfulEvent (i : Nat) (h path : String) (mode : Pages) (keys : List String)
    (e : RequestEvent) : Prop :=
  e.source = i ∧ e.host = h ∧ e.path = path ∧ lawfulQuery mode keys e.query

theorem go_lawful (i h path mode keys fuel q seen pages)
    (prior : ∀ e ∈ seen, lawfulEvent i h path mode keys e)
    (bound : seen.length + fuel ≤ pageCap mode)
    (next : fuel > 0 → lawfulQuery mode keys q) :
    ∀ e ∈ (paginate.go i h path mode keys fuel q seen pages).1,
      lawfulEvent i h path mode keys e := by
  induction fuel generalizing q seen pages with
  | zero => simpa [paginate.go] using prior
  | succ fuel ih =>
    have valid : lawfulEvent i h path mode keys ⟨i,h,path,q⟩ :=
      ⟨rfl,rfl,rfl,next (by omega)⟩
    have extended : ∀ e ∈ (⟨i,h,path,q⟩ :: seen), lawfulEvent i h path mode keys e := by
      simp [valid]
      exact prior
    rw [paginate.go]
    split
    · simpa using prior
    · cases pages with
      | nil => simpa only [List.mem_reverse] using extended
      | cons m ms =>
        cases step : transition h path keys (RequestEvent.mk i h path q :: seen).length mode m with
        | error => simpa only [step,List.mem_reverse] using extended
        | ok result =>
          cases result with
          | none => simpa only [step,List.mem_reverse] using extended
          | some nq =>
            simp only [step]
            apply ih _ _ _ extended (by simp; omega)
            intro positive
            exact transition_lawful (by simp; omega) step

theorem pagination_targets (i h path mode keys pages) :
    ∀ e ∈ (paginate i h path mode keys pages).1, lawfulEvent i h path mode keys e := by
  cases mode <;> simp only [paginate] <;> apply go_lawful <;>
    simp [pageCap,lawfulQuery] <;> intro bound
  exact ⟨1,by omega,by omega,rfl⟩

def validated (h path : String) (mode : Pages) (keys : List String) :
    Nat → Query → List Query → List PageMeta → List Query
  | 0,_,_,_ => []
  | _+1,_,_,[] => []
  | fuel+1,q,seen,m::ms =>
    if seen.contains q then [] else
    match transition h path keys (seen.length+1) mode m with
    | .ok (some next) =>
      if fuel == 0 || (q::seen).contains next then []
      else next :: validated h path mode keys fuel next (q::seen) ms
    | _ => []

def requestFor (i : Nat) (h path : String) (q : Query) : RequestEvent := ⟨i,h,path,q⟩

theorem seen_request (i h path q) (seen : List Query) :
    (seen.map (requestFor i h path)).contains (requestFor i h path q) = seen.contains q := by
  apply Bool.eq_iff_iff.mpr
  simp [requestFor]

theorem reconstruct (i h path mode keys fuel q seen pages) :
    (paginate.go i h path mode keys fuel q (seen.map (requestFor i h path)) pages).1 =
      (seen.reverse ++ (if fuel == 0 || seen.contains q then []
        else q :: validated h path mode keys fuel q seen pages)).map (requestFor i h path) := by
  induction fuel generalizing q seen pages with
  | zero => simp [paginate.go]
  | succ fuel ih =>
    rw [paginate.go]
    unfold requestFor at *
    by_cases prior : q ∈ seen
    · simp [prior]
    cases pages with
    | nil => simp [prior,validated]
    | cons m ms =>
      simp only [List.length_cons,List.length_map]
      cases step : transition h path keys (seen.length+1) mode m with
      | error => simp [prior,validated,step]
      | ok result =>
        cases result with
        | none => simp [prior,validated,step]
        | some next =>
          have recStep := ih next (q::seen) ms
          simp only [List.map_cons] at recStep
          simp [prior,validated,step,recStep]

def initialQuery : Pages → Query
  | .pageNumber p size .. => numbered p size 1
  | _ => []

def validationLog (h path : String) (mode : Pages) (keys : List String) (pages : List PageMeta) :=
  validated h path mode keys (pageCap mode) (initialQuery mode) [] pages

theorem pagination_noninterference (i h path mode keys a b)
    (same : validationLog h path mode keys a = validationLog h path mode keys b) :
    (paginate i h path mode keys a).1 = (paginate i h path mode keys b).1 := by
  have left := reconstruct i h path mode keys (pageCap mode) (initialQuery mode) [] a
  have right := reconstruct i h path mode keys (pageCap mode) (initialQuery mode) [] b
  unfold validationLog at same
  rw [same] at left
  cases mode <;> exact left.trans right.symm

end DanaCore

namespace DanaCore

def sourceValidation (ctx : Context) (s : Source) (x : Input) : List Query :=
  match s.ty.adapter,x with
  | .https h path _ mode _,.pagesInput _ pages =>
    match httpsKeys ctx s.ty.adapter s.ty.accepted.outcome with
    | .ok keys => validationLog h path mode keys (pages.map Page.metadata)
    | .error _ => []
  | _,_ => []

def validationEvents (ctx : Context) (ss : List Source) (xs : List Input) :=
  (ss.zip xs).map fun (s,x) => sourceValidation ctx s x

theorem source_trace {ctx i s a b x y}
    (left : sourceRows ctx i s a = some x) (right : sourceRows ctx i s b = some y)
    (same : sourceValidation ctx s a = sourceValidation ctx s b) : x.1 = y.1 := by
  unfold sourceRows at left right
  unfold sourceValidation at same
  cases ha : s.ty.adapter <;> cases a <;> cases b <;>
    simp [ha] at left right same
  all_goals try obtain ⟨_,rfl⟩ := left; obtain ⟨_,rfl⟩ := right; rfl
  split at same <;> simp_all
  obtain ⟨he,rfl⟩ := left
  obtain ⟨he,rfl⟩ := right
  subst_vars
  exact pagination_noninterference _ _ _ _ _ _ _ same

theorem prepared_trace {ctx i ss a b x y}
    (left : prepareFrom ctx i ss a = some x) (right : prepareFrom ctx i ss b = some y)
    (same : validationEvents ctx ss a = validationEvents ctx ss b) :
    x.flatMap Prod.fst = y.flatMap Prod.fst := by
  induction ss generalizing i a b x y with
  | nil => cases a <;> cases b <;> simp_all [prepareFrom]
  | cons s ss ih =>
    cases a <;> cases b <;> simp [prepareFrom] at left right
    simp [validationEvents] at same
    simp only [Option.bind_eq_some_iff] at left right
    obtain ⟨u,hu,v,hv,eq⟩ := left
    obtain ⟨w,hw,z,hz,eq'⟩ := right
    cases eq
    cases eq'
    rw [List.flatMap_cons,List.flatMap_cons,source_trace hu hw same.1,ih hv hz same.2]

theorem interpreting_control (p ctx tests a b x y)
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (same : validationEvents ctx p.sources a.inputs = validationEvents ctx p.sources b.inputs) :
    let runA := execute ⟨p,ctx,a,tests⟩
    let runB := execute ⟨p,ctx,b,tests⟩
    runA.targets = runB.targets ∧ runA.requests = runB.requests := by
  have traces := prepared_trace left right same
  simp only [execute,left,right,traces]
  split <;> simp
  split <;> simp

end DanaCore

namespace DanaCore

def authorizedRequest (ctx : Context) (s : Source) (i : Nat) (e : RequestEvent) : Prop :=
  match s.ty.adapter with
  | .https h path _ mode _ =>
    ∃ keys, httpsKeys ctx s.ty.adapter s.ty.accepted.outcome = .ok keys ∧
      lawfulEvent i h path mode keys e
  | _ => False

theorem source_authorized {ctx i s input result}
    (run : sourceRows ctx i s input = some result) :
    ∀ e ∈ result.1, authorizedRequest ctx s i e := by
  unfold sourceRows at run
  cases ha : s.ty.adapter <;> cases input <;> simp [ha] at run
  all_goals try obtain ⟨_,rfl⟩ := run; simp
  split at run <;> simp at run
  obtain ⟨_,rfl⟩ := run
  intro e member
  simp only [authorizedRequest,ha]
  exact ⟨_,by assumption,pagination_targets _ _ _ _ _ _ e member⟩

theorem live_authorized {ctx i ss xs results}
    (run : prepareFrom ctx i ss xs = some results) :
    ∀ e ∈ results.flatMap Prod.fst,
      ∃ j s, ss[j]? = some s ∧ authorizedRequest ctx s (i+j) e := by
  induction ss generalizing i xs results with
  | nil => cases xs <;> simp_all [prepareFrom]
  | cons s ss ih =>
    cases xs <;> simp [prepareFrom] at run
    simp only [Option.bind_eq_some_iff] at run
    obtain ⟨u,hu,v,hv,eq⟩ := run
    cases eq
    intro e member
    simp only [List.flatMap_cons,List.mem_append] at member
    rcases member with first | later
    · exact ⟨0,s,rfl,source_authorized hu e first⟩
    · obtain ⟨j,t,found,ok⟩ := ih hv e later
      exact ⟨j+1,t,found,by rw [show i+(j+1) = i+1+j by omega]; exact ok⟩

end DanaCore

namespace DanaCore

theorem test_authorized (ctx t i ss xs l) :
    ∀ e ∈ (testSources ctx t i ss xs l).1,
      ∃ j s, ss[j]? = some s ∧ authorizedRequest ctx s (i+j) e := by
  induction ss generalizing i xs l with
  | nil => simp [testSources]
  | cons s ss ih =>
    intro e member
    have later {ys k} (h : e ∈ (testSources ctx t (i+1) ss ys k).1) :
        ∃ j src, (s::ss)[j]? = some src ∧ authorizedRequest ctx src (i+j) e := by
      obtain ⟨j,src,found,ok⟩ := ih _ _ _ e h
      exact ⟨j+1,src,found,by rw [show i+(j+1) = i+1+j by omega]; exact ok⟩
    rw [testSources] at member
    split at member
    · exact later member
    split at member
    · simp at member
    split at member
    · simp at member
    split at member
    · simp at member
    · rename_i run
      exact ⟨0,s,rfl,source_authorized run e member⟩
    · rename_i run
      rcases List.mem_append.mp member with first|rest
      · exact ⟨0,s,rfl,source_authorized run e first⟩
      · exact later rest

theorem execution_requests_authorized (r : Request) :
    ∀ e ∈ (execute r).requests,
      ∃ i s, r.program.sources[i]? = some s ∧ authorizedRequest r.context s i e := by
  unfold execute
  split
  · simp
  split
  · simp
  split
  · simp
  rename_i run
  intro e member
  rcases List.mem_append.mp member with live|test
  · simpa using live_authorized run e live
  · simp only [List.mem_flatMap,List.mem_map] at test
    obtain ⟨_,⟨⟨t,env⟩,_,rfl⟩,mem⟩ := test
    simpa using test_authorized r.context t 0 r.program.sources env.inputs bottom e mem

end DanaCore
