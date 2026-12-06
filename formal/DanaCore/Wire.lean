import DanaCore.Wire.Base
namespace DanaCore
instance : Wire Base where
  put
    | .int => .atom "int"
    | .decimal => .atom "decimal"
    | .float => .atom "float"
    | .bool => .atom "bool"
    | .text => .atom "text"
    | .bytes => .atom "bytes"
    | .date => .atom "date"
    | .timestamp => .atom "timestamp"
    | .duration => .atom "duration"
  get
    | .atom "int" => some .int
    | .atom "decimal" => some .decimal
    | .atom "float" => some .float
    | .atom "bool" => some .bool
    | .atom "text" => some .text
    | .atom "bytes" => some .bytes
    | .atom "date" => some .date
    | .atom "timestamp" => some .timestamp
    | .atom "duration" => some .duration
    | _ => none

instance : Wire Trust where
  put
    | .trusted => .atom "trusted"
    | .untrusted => .atom "untrusted"
  get
    | .atom "trusted" => some .trusted
    | .atom "untrusted" => some .untrusted
    | _ => none

instance : Wire Risk where
  put
    | .current => .atom "current"
    | .fannedOut => .atom "fanned-out"
    | .nonAdditive => .atom "non-additive"
  get
    | .atom "current" => some .current
    | .atom "fanned-out" => some .fannedOut
    | .atom "non-additive" => some .nonAdditive
    | _ => none

instance : Wire Gen where
  put
    | .raw => .atom "raw"
    | .bucketed => .atom "bucketed"
    | .coarsened => .atom "coarsened"
    | .rounded => .atom "rounded"
  get
    | .atom "raw" => some .raw
    | .atom "bucketed" => some .bucketed
    | .atom "coarsened" => some .coarsened
    | .atom "rounded" => some .rounded
    | _ => none

instance : Wire Unary where
  put
    | .neg => .atom "neg"
    | .not => .atom "not"
    | .trim => .atom "trim"
    | .lower => .atom "lower"
    | .empty => .atom "empty"
    | .coarsen => .atom "coarsen"
    | .validateToken => .atom "validate-token"
    | .toDecimal => .atom "to-decimal"
  get
    | .atom "neg" => some .neg
    | .atom "not" => some .not
    | .atom "trim" => some .trim
    | .atom "lower" => some .lower
    | .atom "empty" => some .empty
    | .atom "coarsen" => some .coarsen
    | .atom "validate-token" => some .validateToken
    | .atom "to-decimal" => some .toDecimal
    | _ => none

instance : Wire Binary where
  put
    | .mul => .atom "mul"
    | .div => .atom "div"
    | .add => .atom "add"
    | .sub => .atom "sub"
    | .eq => .atom "eq"
    | .ne => .atom "ne"
    | .lt => .atom "lt"
    | .le => .atom "le"
    | .gt => .atom "gt"
    | .ge => .atom "ge"
    | .and => .atom "and"
    | .or => .atom "or"
    | .default => .atom "default"
    | .contains => .atom "contains"
  get
    | .atom "mul" => some .mul
    | .atom "div" => some .div
    | .atom "add" => some .add
    | .atom "sub" => some .sub
    | .atom "eq" => some .eq
    | .atom "ne" => some .ne
    | .atom "lt" => some .lt
    | .atom "le" => some .le
    | .atom "gt" => some .gt
    | .atom "ge" => some .ge
    | .atom "and" => some .and
    | .atom "or" => some .or
    | .atom "default" => some .default
    | .atom "contains" => some .contains
    | _ => none

instance : Wire Arm where
  put
    | .ok => .atom "ok"
    | .bad => .atom "bad"
  get
    | .atom "ok" => some .ok
    | .atom "bad" => some .bad
    | _ => none

instance : Wire Kind where
  put
    | .one => .atom "one"
    | .manyToOne => .atom "many-to-one"
    | .many => .atom "many"
    | .leftOne => .atom "left-one"
    | .leftManyToOne => .atom "left-many-to-one"
    | .leftMany => .atom "left-many"
    | .semi => .atom "semi"
    | .anti => .atom "anti"
  get
    | .atom "one" => some .one
    | .atom "many-to-one" => some .manyToOne
    | .atom "many" => some .many
    | .atom "left-one" => some .leftOne
    | .atom "left-many-to-one" => some .leftManyToOne
    | .atom "left-many" => some .leftMany
    | .atom "semi" => some .semi
    | .atom "anti" => some .anti
    | _ => none

instance : Wire Mode where
  put
    | .drop => .atom "drop"
    | .mask => .atom "mask"
  get
    | .atom "drop" => some .drop
    | .atom "mask" => some .mask
    | _ => none

instance : Wire Code where
  put
    | .invalid => .atom "invalid"
    | .denied => .atom "denied"
    | .shape => .atom "shape"
    | .decode => .atom "decode"
    | .constraint => .atom "constraint"
    | .duplicate => .atom "duplicate"
    | .arithmetic => .atom "arithmetic"
    | .validation => .atom "validation"
    | .pagination => .atom "pagination"
    | .pivot => .atom "pivot"
    | .assertion => .atom "assertion"
  get
    | .atom "invalid" => some .invalid
    | .atom "denied" => some .denied
    | .atom "shape" => some .shape
    | .atom "decode" => some .decode
    | .atom "constraint" => some .constraint
    | .atom "duplicate" => some .duplicate
    | .atom "arithmetic" => some .arithmetic
    | .atom "validation" => some .validation
    | .atom "pagination" => some .pagination
    | .atom "pivot" => some .pivot
    | .atom "assertion" => some .assertion
    | _ => none

instance : Wire ScalarTy where
  put
    | ⟨x0, x1⟩ => .seq [put x0, put x1]
  get
    | .seq [x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire Label where
  put
    | ⟨x0, x1⟩ => .seq [putSet x0, put x1]
  get
    | .seq [x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire Grain where
  put
    | ⟨x0, x1⟩ => .seq [ordered (x0.map putSet), put x1]
  get
    | .seq [x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire Origin where
  put
    | ⟨x0, x1⟩ => .seq [put x0, put x1]
  get
    | .seq [x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire ColGrain where
  put
    | ⟨x0, x1⟩ => .seq [put x0, putSet x1]
  get
    | .seq [x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire Field where
  put
    | ⟨x0, x1, x2, x3, x4⟩ => .seq [put x0, put x1, put x2, put x3, put x4]
  get
    | .seq [x0, x1, x2, x3, x4] => do return ⟨(← get x0), (← get x1), (← get x2), (← get x3), (← get x4)⟩
    | _ => none

instance : Wire TableTy where
  put
    | ⟨x0, x1, x2, x3, x4⟩ => .seq [put x0, put x1, put x2, put x3, put x4]
  get
    | .seq [x0, x1, x2, x3, x4] => do
      let v : TableTy := ⟨(← get x0), (← get x1), (← get x2), (← get x3), (← get x4)⟩
      guard (v.fields.map Field.name).Nodup
      return v
    | _ => none

instance : Wire Pages where
  put
    | .single x0 => .seq [.atom "single", put x0]
    | .pageNumber x0 x1 x2 x3 x4 => .seq [.atom "page-number", put x0, put x1, put x2, put x3, put x4]
    | .cursor x0 x1 x2 x3 => .seq [.atom "cursor", put x0, put x1, put x2, put x3]
    | .linkHeader x0 x1 => .seq [.atom "link-header", put x0, put x1]
  get
    | .seq [.atom "single", x0] => do return .single (← get x0)
    | .seq [.atom "page-number", x0, x1, x2, x3, x4] => do return .pageNumber (← get x0) (← get x1) (← get x2) (← get x3) (← get x4)
    | .seq [.atom "cursor", x0, x1, x2, x3] => do return .cursor (← get x0) (← get x1) (← get x2) (← get x3)
    | .seq [.atom "link-header", x0, x1] => do return .linkHeader (← get x0) (← get x1)
    | _ => none

instance : Wire Adapter where
  put
    | .db x0 x1 => .seq [.atom "db", put x0, put x1]
    | .file x0 => .seq [.atom "file", put x0]
    | .https x0 x1 x2 x3 x4 => .seq [.atom "https", put x0, put x1, put x2, put x3, putSet x4]
  get
    | .seq [.atom "db", x0, x1] => do return .db (← get x0) (← get x1)
    | .seq [.atom "file", x0] => do return .file (← get x0)
    | .seq [.atom "https", x0, x1, x2, x3, x4] => do return .https (← get x0) (← get x1) (← get x2) (← get x3) (← get x4)
    | _ => none

instance : Wire Destination where
  put
    | .stdout => .atom "stdout"
    | .file x0 x1 x2 => .seq [.atom "file", put x0, put x1, put x2]
    | .dbUpsert x0 x1 x2 => .seq [.atom "db-upsert", put x0, put x1, put x2]
  get
    | .atom "stdout" => some .stdout
    | .seq [.atom "file", x0, x1, x2] => do return .file (← get x0) (← get x1) (← get x2)
    | .seq [.atom "db-upsert", x0, x1, x2] => do return .dbUpsert (← get x0) (← get x1) (← get x2)
    | _ => none

instance : Wire SourceTy where
  put
    | ⟨x0, x1, x2⟩ => .seq [put x0, put x1, put x2]
  get
    | .seq [x0, x1, x2] => do return ⟨(← get x0), (← get x1), (← get x2)⟩
    | _ => none

instance : Wire SinkTy where
  put
    | ⟨x0, x1, x2⟩ => .seq [put x0, put x1, putSet x2]
  get
    | .seq [x0, x1, x2] => do return ⟨(← get x0), (← get x1), (← get x2)⟩
    | _ => none

instance : Wire LinkTarget where
  put
    | ⟨x0, x1, x2, x3, x4⟩ => .seq [.atom "link-target", put x0, put x1, put x2, put x3, put x4]
  get
    | .seq [.atom "link-target", x0, x1, x2, x3, x4] => do return ⟨(← get x0), (← get x1), (← get x2), (← get x3), (← get x4)⟩
    | _ => none

instance : Wire PageMeta where
  put
    | .stop => .atom "stop"
    | .hasMore x0 => .seq [.atom "has-more", put x0]
    | .cursor x0 => .seq [.atom "cursor", put x0]
    | .link x0 => .seq [.atom "link", put x0]
    | .malformedMeta => .atom "malformed-meta"
  get
    | .atom "stop" => some .stop
    | .seq [.atom "has-more", x0] => do return .hasMore (← get x0)
    | .seq [.atom "cursor", x0] => do return .cursor (← get x0)
    | .seq [.atom "link", x0] => do return .link (← get x0)
    | .atom "malformed-meta" => some .malformedMeta
    | _ => none

instance : Wire RequestEvent where
  put
    | ⟨x0, x1, x2, x3⟩ => .seq [.atom "req", put x0, put x1, put x2, put x3]
  get
    | .seq [.atom "req", x0, x1, x2, x3] => do return ⟨(← get x0), (← get x1), (← get x2), (← get x3)⟩
    | _ => none

def putPayload : Payload → Sx
  | .none => .atom "none"
  | .int n | .decimal n | .date n | .timestamp n | .duration n => put n
  | .bool b => put b
  | .text s => put s
  | .bytes xs => .str (bytesHex xs)
  | .float b => .str (String.join ((List.range 8).reverse.map fun i => byteHex (b.toNat / 256^i % 256)))

def bounded (x : Sx) (lo hi : Int) : Option Int := do
  let n : Int ← get x
  guard (lo ≤ n && n ≤ hi)
  return n

def getPayload (t : ScalarTy) (x : Sx) : Option Payload := do
  if let .atom "none" := x then
    guard t.nullable
    return .none
  match t.base with
  | .int => .int <$> bounded x (-(2^63)) (2^63-1)
  | .duration => .duration <$> bounded x (-(2^63)) (2^63-1)
  | .decimal => .decimal <$> bounded x (1-2^127) (2^127-1)
  | .date => .date <$> bounded x (-719162) 2932896
  | .timestamp => .timestamp <$> bounded x (-62135596800000000) 253402300799999999
  | .bool => .bool <$> get x
  | .text => .text <$> get x
  | .bytes => return .bytes (← unhex (← get (α := String) x).toList).toArray
  | .float =>
    let bs ← unhex (← get (α := String) x).toList
    let n := bs.foldl (fun n b => n*256+b.toNat) 0
    guard (bs.length == 8 && n != 2^63 && n / 2^52 % 2048 != 2047)
    return .float (UInt64.ofNat n)

instance : Wire Value where
  put v := .seq [put v.ty,putPayload v.payload]
  get
    | .seq [t,x] => do
      let ty ← get t
      return ⟨ty,← getPayload ty x⟩
    | _ => none

partial def putExpr : Expr → Sx
  | .e t l f g term =>
    let body := match term with
      | .lit v => [Sx.atom "lit",put v]
      | .field n => [.atom "field",put n]
      | .if a b c => [.atom "if",putExpr a,putExpr b,putExpr c]
      | .un op a => [.atom "un",put op,putExpr a]
      | .bin op a b => [.atom "bin",put op,putExpr a,putExpr b]
      | .bucket a w => [.atom "bucket",putExpr a,put w]
      | .round a n => [.atom "round",putExpr a,put n]
      | .interpolate s xs => [.atom "interpolate",put s,.seq (xs.map fun (e,z) => .seq [putExpr e,put z])]
    .seq [.atom "e",put t,put l,put f,put g,.seq body]

partial def getExpr : Sx → Option Expr
  | .seq [.atom "e",t,l,f,g,.seq body] => do
    let term : Term ← (match body with
      | [.atom "lit",v] => do return .lit (← get v)
      | [.atom "field",n] => do return .field (← get n)
      | [.atom "if",a,b,c] => do return .if (← getExpr a) (← getExpr b) (← getExpr c)
      | [.atom "un",op,a] => do return .un (← get op) (← getExpr a)
      | [.atom "bin",op,a,b] => do return .bin (← get op) (← getExpr a) (← getExpr b)
      | [.atom "bucket",a,w] => do return .bucket (← getExpr a) (← get w)
      | [.atom "round",a,n] => do return .round (← getExpr a) (← get n)
      | [.atom "interpolate",s,.seq xs] => do
        let parts ← xs.mapM fun
          | .seq [e,z] => do return (← getExpr e, ← get (α := String) z)
          | _ => none
        return .interpolate (← get s) parts
      | _ => none)
    return .e (← get t) (← get l) (← get f) (← get g) term
  | _ => none

instance : Wire Expr := ⟨putExpr,getExpr⟩

instance : Wire Column where
  put
    | ⟨x0, x1, x2, x3, x4, x5, x6⟩ => .seq [put x0, put x1, put x2, put x3, put x4, put x5, put x6]
  get
    | .seq [x0, x1, x2, x3, x4, x5, x6] => do return ⟨(← get x0), (← get x1), (← get x2), (← get x3), (← get x4), (← get x5), (← get x6)⟩
    | _ => none

instance : Wire Source where
  put
    | ⟨x0, x1, x2, x3⟩ => .seq [put x0, put x1, put x2, .seq (x3.map putSet)]
  get
    | .seq [x0, x1, x2, x3] => do
      let v : Source := ⟨(← get x0), (← get x1), (← get x2), (← get x3)⟩
      guard (v.columns.map Column.name).Nodup
      guard (v.columns.map Column.raw).Nodup
      guard v.keys.Nodup
      return v
    | _ => none

instance : Wire Sink where
  put
    | ⟨x0, x1, x2⟩ => .seq [put x0, put x1, put x2]
  get
    | .seq [x0, x1, x2] => do return ⟨(← get x0), (← get x1), (← get x2)⟩
    | _ => none

instance : Wire Order where
  put
    | .asc x0 => .seq [.atom "asc", put x0]
    | .desc x0 => .seq [.atom "desc", put x0]
  get
    | .seq [.atom "asc", x0] => do return .asc (← get x0)
    | .seq [.atom "desc", x0] => do return .desc (← get x0)
    | _ => none

instance : Wire Agg where
  put
    | .count => .seq [.atom "count"]
    | .min x0 => .seq [.atom "min", put x0]
    | .max x0 => .seq [.atom "max", put x0]
    | .sum x0 => .seq [.atom "sum", put x0]
    | .mean x0 => .seq [.atom "mean", put x0]
    | .countDistinct x0 => .seq [.atom "count-distinct", put x0]
    | .countIf x0 => .seq [.atom "count-if", put x0]
    | .stddev x0 => .seq [.atom "stddev", put x0]
    | .variance x0 => .seq [.atom "variance", put x0]
    | .median x0 => .seq [.atom "median", put x0]
    | .percentile x0 x1 => .seq [.atom "percentile", put x0, put x1]
  get
    | .seq [.atom "count"] => some .count
    | .seq [.atom "min", x0] => do return .min (← get x0)
    | .seq [.atom "max", x0] => do return .max (← get x0)
    | .seq [.atom "sum", x0] => do return .sum (← get x0)
    | .seq [.atom "mean", x0] => do return .mean (← get x0)
    | .seq [.atom "count-distinct", x0] => do return .countDistinct (← get x0)
    | .seq [.atom "count-if", x0] => do return .countIf (← get x0)
    | .seq [.atom "stddev", x0] => do return .stddev (← get x0)
    | .seq [.atom "variance", x0] => do return .variance (← get x0)
    | .seq [.atom "median", x0] => do return .median (← get x0)
    | .seq [.atom "percentile", x0, x1] => do return .percentile (← get x0) (← bounded x1 (-(2^127)) (2^127-1))
    | _ => none

instance : Wire Win where
  put
    | .lag x0 => .seq [.atom "lag", put x0]
    | .lead x0 => .seq [.atom "lead", put x0]
    | .rowNumber => .seq [.atom "row-number"]
    | .rank => .seq [.atom "rank"]
    | .runningSum x0 => .seq [.atom "running-sum", put x0]
    | .rollingMean x0 x1 => .seq [.atom "rolling-mean", put x0, put x1]
  get
    | .seq [.atom "lag", x0] => do return .lag (← get x0)
    | .seq [.atom "lead", x0] => do return .lead (← get x0)
    | .seq [.atom "row-number"] => some .rowNumber
    | .seq [.atom "rank"] => some .rank
    | .seq [.atom "running-sum", x0] => do return .runningSum (← get x0)
    | .seq [.atom "rolling-mean", x0, x1] => do return .rollingMean (← get x0) (← get x1)
    | _ => none

def getBindings [Wire α] (x : Sx) : Option (List (String × α)) := do
  let xs : List (String × α) ← get x
  guard (xs.map Prod.fst).Nodup
  return xs

instance : Wire Op where
  put
    | .read x0 x1 => .seq [.atom "read", put x0, put x1]
    | .«where» x0 x1 => .seq [.atom "where", put x0, put x1]
    | .select x0 x1 => .seq [.atom "select", put x0, put x1]
    | .drop x0 x1 => .seq [.atom "drop", put x0, put x1]
    | .rename x0 x1 => .seq [.atom "rename", put x0, put x1]
    | .derive x0 x1 => .seq [.atom "derive", put x0, put x1]
    | .«sort» x0 x1 => .seq [.atom "sort", put x0, put x1]
    | .limit x0 x1 => .seq [.atom "limit", put x0, put x1]
    | .distinct x0 => .seq [.atom "distinct", put x0]
    | .dedupe x0 x1 => .seq [.atom "dedupe", put x0, put x1]
    | .join x0 x1 x2 x3 => .seq [.atom "join", put x0, put x1, put x2, put x3]
    | .union x0 x1 => .seq [.atom "union", put x0, put x1]
    | .summarize x0 x1 x2 => .seq [.atom "summarize", put x0, put x1, put x2]
    | .window x0 x1 x2 x3 => .seq [.atom "window", put x0, put x1, put x2, put x3]
    | .wider x0 x1 x2 x3 => .seq [.atom "wider", put x0, put x1, put x2, put x3]
    | .longer x0 x1 x2 x3 => .seq [.atom "longer", put x0, put x1, put x2, put x3]
    | .redact x0 x1 => .seq [.atom "redact", put x0, put x1]
    | .pseudonymize x0 x1 x2 x3 => .seq [.atom "pseudonymize", put x0, put x1, put x2, put x3]
    | .groups x0 x1 x2 x3 => .seq [.atom "groups", put x0, put x1, put x2, put x3]
    | .cells x0 x1 x2 x3 => .seq [.atom "cells", put x0, put x1, put x2, put x3]
    | .shuffle x0 => .seq [.atom "shuffle", put x0]
    | .declassify x0 x1 x2 => .seq [.atom "declassify", put x0, put x1, put x2]
  get
    | .seq [.atom "read", x0, x1] => do return .read (← get x0) (← get x1)
    | .seq [.atom "where", x0, x1] => do return .«where» (← get x0) (← get x1)
    | .seq [.atom "select", x0, x1] => do return .select (← get x0) (← get x1)
    | .seq [.atom "drop", x0, x1] => do return .drop (← get x0) (← get x1)
    | .seq [.atom "rename", x0, x1] => do
      let pairs : List (String × String) ← getBindings x1
      guard (pairs.map Prod.snd).Nodup
      return .rename (← get x0) pairs
    | .seq [.atom "derive", x0, x1] => do return .derive (← get x0) (← getBindings x1)
    | .seq [.atom "sort", x0, x1] => do return .«sort» (← get x0) (← get x1)
    | .seq [.atom "limit", x0, x1] => do return .limit (← get x0) (← get x1)
    | .seq [.atom "distinct", x0] => do return .distinct (← get x0)
    | .seq [.atom "dedupe", x0, x1] => do return .dedupe (← get x0) (← get x1)
    | .seq [.atom "join", x0, x1, x2, x3] => do return .join (← get x0) (← get x1) (← get x2) (← get x3)
    | .seq [.atom "union", x0, x1] => do return .union (← get x0) (← get x1)
    | .seq [.atom "summarize", x0, x1, x2] => do return .summarize (← get x0) (← get x1) (← getBindings x2)
    | .seq [.atom "window", x0, x1, x2, x3] => do return .window (← get x0) (← get x1) (← get x2) (← getBindings x3)
    | .seq [.atom "wider", x0, x1, x2, x3] => do return .wider (← get x0) (← get x1) (← get x2) (← get x3)
    | .seq [.atom "longer", x0, x1, x2, x3] => do return .longer (← get x0) (← get x1) (← get x2) (← get x3)
    | .seq [.atom "redact", x0, x1] => do return .redact (← get x0) (← get x1)
    | .seq [.atom "pseudonymize", x0, x1, x2, x3] => do return .pseudonymize (← get x0) (← get x1) (← get x2) (← get x3)
    | .seq [.atom "groups", x0, x1, x2, x3] => do return .groups (← get x0) (← get x1) (← get x2) (← get x3)
    | .seq [.atom "cells", x0, x1, x2, x3] => do return .cells (← get x0) (← get x1) (← get x2) (← get x3)
    | .seq [.atom "shuffle", x0] => do return .shuffle (← get x0)
    | .seq [.atom "declassify", x0, x1, x2] => do return .declassify (← get x0) (← get x1) (← get x2)
    | _ => none

instance : Wire Plan where
  put
    | ⟨x0, x1⟩ => .seq [.atom "p", put x0, put x1]
  get
    | .seq [.atom "p", x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire Fake where
  put
    | .rows x0 x1 => .seq [.atom "rows", put x0, put x1]
    | .pages x0 x1 => .seq [.atom "pages", put x0, put x1]
    | .secret x0 x1 => .seq [.atom "secret", put x0, put x1]
  get
    | .seq [.atom "rows", x0, x1] => do return .rows (← get x0) (← get x1)
    | .seq [.atom "pages", x0, x1] => do return .pages (← get x0) (← get x1)
    | .seq [.atom "secret", x0, x1] => do return .secret (← get x0) (← get x1)
    | _ => none

instance : Wire Assertion where
  put
    | .«assert» x0 => .seq [.atom "assert", put x0]
    | .equal x0 x1 => .seq [.atom "equal", put x0, put x1]
  get
    | .seq [.atom "assert", x0] => do return .«assert» (← get x0)
    | .seq [.atom "equal", x0, x1] => do return .equal (← get x0) (← get x1)
    | _ => none

instance : Wire Test where
  put
    | ⟨x0, x1, x2⟩ => .seq [put x0, put x1, put x2]
  get
    | .seq [x0, x1, x2] => do
      let v : Test := ⟨(← get x0), (← get x1), (← get x2)⟩
      guard (v.fakes.map fun | .secret k _ => Sum.inl k | .rows i _ | .pages i _ => Sum.inr i).Nodup
      return v
    | _ => none

instance : Wire Program where
  put
    | ⟨x0, x1, x2, x3, x4⟩ => .seq [.atom "dana-ir", .atom "2.0", putSet x0, put x1, put x2, put x3, put x4]
  get
    | .seq [.atom "dana-ir", .atom "2.0", x0, x1, x2, x3, x4] => do
      let v : Program := ⟨(← get x0), (← get x1), (← get x2), (← get x3), (← get x4)⟩
      guard (v.sources.map Source.name).Nodup
      guard (v.sinks.map Sink.name).Nodup
      guard (v.tests.map Test.title).Nodup
      return v
    | _ => none

instance : Wire Target where
  put
    | .file x0 => .seq [.atom "file", put x0]
    | .db x0 x1 => .seq [.atom "db", put x0, put x1]
  get
    | .seq [.atom "file", x0] => do return .file (← get x0)
    | .seq [.atom "db", x0, x1] => do return .db (← get x0) (← get x1)
    | _ => none

instance : Wire Grant where
  put
    | .allowRead x0 x1 => .seq [.atom "allow-read", put x0, putSet x1]
    | .allowWrite x0 x1 => .seq [.atom "allow-write", put x0, putSet x1]
    | .allowExport x0 x1 => .seq [.atom "allow-export", put x0, putSet x1]
    | .allowHttps x0 x1 x2 x3 x4 => .seq [.atom "allow-https", put x0, put x1, put x2, putSet x3, putSet x4]
    | .allowSecret x0 => .seq [.atom "allow-secret", put x0]
  get
    | .seq [.atom "allow-read", x0, x1] => do return .allowRead (← get x0) (← get x1)
    | .seq [.atom "allow-write", x0, x1] => do return .allowWrite (← get x0) (← get x1)
    | .seq [.atom "allow-export", x0, x1] => do return .allowExport (← get x0) (← get x1)
    | .seq [.atom "allow-https", x0, x1, x2, x3, x4] => do return .allowHttps (← get x0) (← get x1) (← get x2) (← get x3) (← get x4)
    | .seq [.atom "allow-secret", x0] => do return .allowSecret (← get x0)
    | _ => none

def grantIdentity : Grant → Grant
  | .allowRead x _ => .allowRead x []
  | .allowWrite x _ => .allowWrite x []
  | .allowExport x _ => .allowExport x []
  | .allowHttps h p k _ _ => .allowHttps h p k [] []
  | .allowSecret k => .allowSecret k

instance : Wire Context where
  put
    | ⟨x0, x1, x2, x3, x4, x5⟩ => .seq [put x0, put x1, put x2, putSet x3,
      ordered (x4.map fun (i,r,ts) => .seq [put i,put r,putSet ts]),
      ordered (x5.map fun (i,ns) => .seq [put i,putSet ns])]
  get
    | .seq [x0, x1, x2, x3, x4, x5] => do
      let c := Context.mk (← get x0) (← get x1) (← get x2) (← get x3) (← get x4) (← get x5)
      guard (c.grants.map grantIdentity).Nodup
      guard (c.approvals.map Prod.fst).Nodup
      guard (c.coarser.map Prod.fst).Nodup
      return c
    | _ => none

instance : Wire MacEntry where
  put
    | ⟨x0, x1, x2, x3, x4⟩ => .seq [put x0, put x1, put x2, put x3, put x4]
  get
    | .seq [x0, x1, x2, x3, x4] => do return ⟨(← get x0), (← get x1), (← get x2), (← get x3), (← get x4)⟩
    | _ => none

instance : Wire Record where
  put
    | .row x0 => .seq [.atom "row", put x0]
    | .invalid x0 x1 => .seq [.atom "invalid", put x0, put x1]
  get
    | .seq [.atom "row", x0] => do return .row (← get x0)
    | .seq [.atom "invalid", x0, x1] => do return .invalid (← get x0) (← get x1)
    | _ => none

instance : Wire Page where
  put
    | ⟨x0, x1⟩ => .seq [.atom "page", put x0, put x1]
  get
    | .seq [.atom "page", x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire Input where
  put
    | .rowsInput x0 x1 => .seq [.atom "rows-input", put x0, put x1]
    | .pagesInput x0 x1 => .seq [.atom "pages-input", put x0, put x1]
  get
    | .seq [.atom "rows-input", x0, x1] => do return .rowsInput (← get x0) (← get x1)
    | .seq [.atom "pages-input", x0, x1] => do return .pagesInput (← get x0) (← get x1)
    | _ => none

instance : Wire Environment where
  put
    | ⟨x0, x1, x2⟩ => .seq [put x0, putSet x1, putSet x2]
  get
    | .seq [x0, x1, x2] => do
      let e := Environment.mk (← get x0) (← get x1) (← get x2)
      guard (e.inputs.map fun | .rowsInput i _ | .pagesInput i _ => i).Nodup
      guard (e.permutations.map fun (i,n,_) => (i,n)).Nodup
      guard (e.macs.map fun m => (m.key,m.version,m.field,m.value)).Nodup
      return e
    | _ => none

instance : Wire Request where
  put
    | ⟨x0, x1, x2, x3⟩ => .seq [.atom "eval", .atom "2.0", put x0, put x1, put x2, put x3]
  get
    | .seq [.atom "eval", .atom "2.0", x0, x1, x2, x3] => do return ⟨(← get x0), (← get x1), (← get x2), (← get x3)⟩
    | _ => none

instance : Wire Intent where
  put
    | ⟨x0, x1⟩ => .seq [put x0, put x1]
  get
    | .seq [x0, x1] => do return ⟨(← get x0), (← get x1)⟩
    | _ => none

instance : Wire Result where
  put
    | .ok x0 x1 x2 x3 => .seq [.atom "ok", .atom "2.0", put x0, put x1, put x2, put x3]
    | .error x0 x1 => .seq [.atom "error", .atom "2.0", put x0, put x1]
  get
    | .seq [.atom "ok", .atom "2.0", x0, x1, x2, x3] => do
      let bags : List Bag ← get x0
      let intents : List Intent ← get x2
      guard (bags.map Prod.fst).Nodup
      guard (intents.map Intent.sink).Nodup
      return .ok bags (← get x1) intents (← get x3)
    | .seq [.atom "error", .atom "2.0", x0, x1] => do return .error (← get x0) (← get x1)
    | _ => none

end DanaCore
