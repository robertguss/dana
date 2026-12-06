import DanaCore.Confidentiality
import DanaCore.RequestSafety

namespace DanaCore

def metadata : Input → List PageMeta
  | .rowsInput .. => []
  | .pagesInput _ pages => pages.map Page.metadata

def lowPages (L : TagSet) : List Source → List Input → List Input → Prop
  | [],[],[] => True
  | s::ss,a::xs,b::ys =>
    (s.ty.accepted.axes.within L = true → metadata a = metadata b) ∧ lowPages L ss xs ys
  | _,_,_ => False

theorem metadata_validation {ctx s a b x y i}
    (left : sourceRows ctx i s a = some x) (right : sourceRows ctx i s b = some y)
    (same : metadata a = metadata b) : x.1 = y.1 := by
  apply source_trace left right
  unfold sourceValidation
  cases ha : s.ty.adapter <;> cases a <;> cases b <;>
    simp_all [sourceRows,metadata]

theorem authorized_index {ctx s i e} (h : authorizedRequest ctx s i e) : e.source = i := by
  unfold authorizedRequest at h
  split at h
  · obtain ⟨_,_,law⟩ := h
    exact law.1
  · contradiction

def requestVisible (L : TagSet) (p : Program) (e : RequestEvent) : Bool :=
  (p.sources[e.source]?.map fun s => s.ty.accepted.axes.within L).getD false

theorem hidden_source (L p ctx i s a x)
    (found : p.sources[i]? = some s)
    (hidden : s.ty.accepted.axes.within L = false)
    (run : sourceRows ctx i s a = some x) :
    x.1.filter (requestVisible L p) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e mem
  obtain ⟨inTrace,visible⟩ := List.mem_filter.mp mem
  have idx := authorized_index (source_authorized run e inTrace)
  simp [requestVisible,idx,found,hidden] at visible

theorem prepared_visible (L p ctx i ss a b x y)
    (suffix : ∀ j, p.sources[i+j]? = ss[j]?)
    (left : prepareFrom ctx i ss a = some x) (right : prepareFrom ctx i ss b = some y)
    (same : lowPages L ss a b) :
    (x.flatMap Prod.fst).filter (requestVisible L p) =
    (y.flatMap Prod.fst).filter (requestVisible L p) := by
  induction ss generalizing i a b x y with
  | nil => cases a <;> cases b <;> simp_all [prepareFrom]
  | cons s ss ih =>
    cases a <;> cases b <;> simp [prepareFrom] at left right
    simp only [Option.bind_eq_some_iff] at left right
    obtain ⟨u,hu,v,hv,eq⟩ := left
    obtain ⟨w,hw,z,hz,eq'⟩ := right
    cases eq
    cases eq'
    rw [lowPages] at same
    have next : ∀ j, p.sources[i+1+j]? = ss[j]? := by
      intro j
      rw [show i+1+j = i+(j+1) by omega,suffix]
      rfl
    rw [List.flatMap_cons,List.flatMap_cons,List.filter_append,List.filter_append,ih _ _ _ _ _ next hv hz same.2]
    cases vis : s.ty.accepted.axes.within L with
    | true => rw [metadata_validation hu hw (same.1 vis)]
    | false =>
      have found : p.sources[i]? = some s := suffix 0
      rw [hidden_source L p ctx i s _ _ found vis hu,hidden_source L p ctx i s _ _ found vis hw]

theorem request_noninterference (L p ctx tests a b x y)
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (same : lowPages L p.sources a.inputs b.inputs) :
    visibleRequests L p (execute ⟨p,ctx,a,tests⟩).requests =
    visibleRequests L p (execute ⟨p,ctx,b,tests⟩).requests := by
  have eq := prepared_visible L p ctx 0 p.sources _ _ _ _ (by simp) left right same
  unfold requestVisible at eq
  simp only [execute,left,right]
  split
  · rfl
  split
  · rfl
  simp only [visibleRequests,List.filter_append,eq]

theorem protected_transcript (handle L p ctx tests a b x y)
    (left : prepareSources p ctx a = some x) (right : prepareSources p ctx b = some y)
    (same : lowPages L p.sources a.inputs b.inputs)
    (hidden : (jobOutcome p).within L = false) :
    observe handle L p (execute ⟨p,ctx,a,tests⟩) = observe handle L p (execute ⟨p,ctx,b,tests⟩) := by
  simp [observe,transcript,hidden,request_noninterference L p ctx tests a b x y left right same]

end DanaCore
