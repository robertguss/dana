import DanaCore.Syntax

namespace DanaCore

def cleanToken (s : String) : Bool :=
  s.toList.all fun c => c.toNat ≥ 32 && (c.toNat < 127 || c.toNat > 159)

def numbered (param : String) (size n : Nat) : Query :=
  [(param, toString n), ("per_page", toString size)]

def transition (host path : String) (keys : List String) (n : Nat) :
    Pages → PageMeta → Except Code (Option Query)
  | .single _, .stop
  | .pageNumber .., .hasMore false
  | .cursor .., .cursor none
  | .linkHeader .., .link none => .ok none
  | .pageNumber param size .., .hasMore true => .ok (some (numbered param size (n+1)))
  | .cursor param .., .cursor (some t) =>
    if cleanToken t then .ok (some [(param,t)]) else .error .pagination
  | .linkHeader .., .link (some t) =>
    if t.scheme == "https" && t.host == host && t.port == 443 && t.path == path &&
       t.query.all (fun (k,v) => keys.contains k && cleanToken v)
    then .ok (some t.query) else .error .pagination
  | _, _ => .error .pagination

def paginate (source : Nat) (host path : String) (mode : Pages) (keys : List String)
    (pages : List PageMeta) : List RequestEvent × Except Code Unit :=
  let (cap, first) := match mode with
    | .single _ => (1, [])
    | .pageNumber p size _ _ k => (k, numbered p size 1)
    | .cursor _ _ _ k | .linkHeader _ k => (k, [])
  go cap first [] pages
where
  go : Nat → Query → List RequestEvent → List PageMeta → List RequestEvent × Except Code Unit
    | 0, _, seen, _ => (seen.reverse, .error .pagination)
    | fuel+1, q, seen, rest =>
      let event : RequestEvent := ⟨source,host,path,q⟩
      if seen.contains event then (seen.reverse, .error .pagination) else
      let emitted := event :: seen
      match rest with
      | [] => (emitted.reverse, .error .pagination)
      | m :: ms =>
        match transition host path keys emitted.length mode m with
        | .error e => (emitted.reverse, .error e)
        | .ok none => (emitted.reverse, if ms.isEmpty then .ok () else .error .pagination)
        | .ok (some next) => go fuel next emitted ms

end DanaCore
