namespace DanaCore
abbrev Digest := Array UInt8
abbrev Query := (List (String × String))
abbrev Key := (List String)
abbrev TagSet := (List String)
inductive Base where
  | int
  | decimal
  | float
  | bool
  | text
  | bytes
  | date
  | timestamp
  | duration
  deriving Repr, DecidableEq

inductive Trust where
  | trusted
  | untrusted
  deriving Repr, DecidableEq

inductive Risk where
  | current
  | fannedOut
  | nonAdditive
  deriving Repr, DecidableEq

inductive Gen where
  | raw
  | bucketed
  | coarsened
  | rounded
  deriving Repr, DecidableEq

inductive Unary where
  | neg
  | not
  | trim
  | lower
  | empty
  | coarsen
  | validateToken
  | toDecimal
  deriving Repr, DecidableEq

inductive Binary where
  | mul
  | div
  | add
  | sub
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  | and
  | or
  | default
  | contains
  deriving Repr, DecidableEq

inductive Arm where
  | ok
  | bad
  deriving Repr, DecidableEq

inductive Kind where
  | one
  | manyToOne
  | many
  | leftOne
  | leftManyToOne
  | leftMany
  | semi
  | anti
  deriving Repr, DecidableEq

inductive Mode where
  | drop
  | mask
  deriving Repr, DecidableEq

inductive Code where
  | invalid
  | denied
  | shape
  | decode
  | constraint
  | duplicate
  | arithmetic
  | validation
  | pagination
  | pivot
  | assertion
  deriving Repr, DecidableEq

structure ScalarTy where
  base : Base
  nullable : Bool
  deriving Repr, DecidableEq

structure Label where
  tags : TagSet
  trust : Trust
  deriving Repr, DecidableEq

structure Grain where
  keys : (List Key)
  singleton : Bool
  deriving Repr, DecidableEq

structure Origin where
  plan : Nat
  determinant : (List String)
  deriving Repr, DecidableEq

structure ColGrain where
  risk : Risk
  origins : (List Origin)
  deriving Repr, DecidableEq

structure Field where
  name : String
  ty : ScalarTy
  label : Label
  grain : ColGrain
  gen : Gen
  deriving Repr, DecidableEq

structure TableTy where
  fields : (List Field)
  membership : Label
  order : Label
  grain : Grain
  outcome : Label
  deriving Repr, DecidableEq

inductive Pages where
  | single (x0 : String)
  | pageNumber (x0 : String) (x1 : Nat) (x2 : String) (x3 : String) (x4 : Nat)
  | cursor (x0 : String) (x1 : String) (x2 : String) (x3 : Nat)
  | linkHeader (x0 : String) (x1 : Nat)
  deriving Repr, DecidableEq

inductive Adapter where
  | db (x0 : String) (x1 : String)
  | file (x0 : String)
  | https (x0 : String) (x1 : String) (x2 : (Option String)) (x3 : Pages) (x4 : TagSet)
  deriving Repr, DecidableEq

inductive Destination where
  | stdout
  | file (x0 : String) (x1 : Bool) (x2 : Bool)
  | dbUpsert (x0 : String) (x1 : String) (x2 : (List String))
  deriving Repr, DecidableEq

structure SourceTy where
  adapter : Adapter
  accepted : TableTy
  quarantine : (Option TableTy)
  deriving Repr, DecidableEq

structure SinkTy where
  destination : Destination
  input : TableTy
  allows : TagSet
  deriving Repr, DecidableEq

structure LinkTarget where
  scheme : String
  host : String
  port : Nat
  path : String
  query : Query
  deriving Repr, DecidableEq

inductive PageMeta where
  | stop
  | hasMore (x0 : Bool)
  | cursor (x0 : (Option String))
  | link (x0 : (Option LinkTarget))
  | malformedMeta
  deriving Repr, DecidableEq

structure RequestEvent where
  source : Nat
  host : String
  path : String
  query : Query
  deriving Repr, DecidableEq

inductive Payload where
  | none
  | int (i : Int)
  | decimal (i : Int)
  | float (bits : UInt64)
  | bool (b : Bool)
  | text (s : String)
  | bytes (b : Array UInt8)
  | date (days : Int)
  | timestamp (micros : Int)
  | duration (micros : Int)
  deriving Repr, DecidableEq

structure Value where
  ty : ScalarTy
  payload : Payload
  deriving Repr, DecidableEq

mutual
inductive Expr where
  | e (ty : ScalarTy) (label failure : Label) (grain : ColGrain) (term : Term)
  deriving Repr, BEq
inductive Term where
  | lit (value : Value)
  | field (name : String)
  | «if» (condition yes no : Expr)
  | un (op : Unary) (arg : Expr)
  | bin (op : Binary) (left right : Expr)
  | interpolate (start : String) (parts : List (Expr × String))
  | bucket (arg : Expr) (width : Nat)
  | round (arg : Expr) (scale : Nat)
  deriving Repr, BEq
end
abbrev NamedExpr := (String × Expr)
abbrev Permutation := (Nat × Nat × (List Nat))
abbrev Approval := (Nat × String × TagSet)
abbrev Domain := (Nat × (List String))
abbrev Bag := (Nat × (List (List Value)))
structure Column where
  name : String
  raw : String
  ty : ScalarTy
  label : Label
  risk : Risk
  person : Bool
  predicate : (Option Expr)
  deriving Repr, BEq

structure Source where
  name : String
  ty : SourceTy
  columns : (List Column)
  keys : (List Key)
  deriving Repr, BEq

structure Sink where
  name : String
  ty : SinkTy
  plan : Nat
  deriving Repr, DecidableEq

inductive Order where
  | asc (x0 : String)
  | desc (x0 : String)
  deriving Repr, DecidableEq

inductive Agg where
  | count
  | min (x0 : Expr)
  | max (x0 : Expr)
  | sum (x0 : Expr)
  | mean (x0 : Expr)
  | countDistinct (x0 : Expr)
  | countIf (x0 : Expr)
  | stddev (x0 : Expr)
  | variance (x0 : Expr)
  | median (x0 : Expr)
  | percentile (x0 : Expr) (x1 : Int)
  deriving Repr, BEq

inductive Win where
  | lag (x0 : Expr)
  | lead (x0 : Expr)
  | rowNumber
  | rank
  | runningSum (x0 : Expr)
  | rollingMean (x0 : Expr) (x1 : Nat)
  deriving Repr, BEq

abbrev NamedAgg := (String × Agg)
abbrev NamedWin := (String × Win)
inductive Op where
  | read (x0 : Nat) (x1 : Arm)
  | «where» (x0 : Nat) (x1 : Expr)
  | select (x0 : Nat) (x1 : (List String))
  | drop (x0 : Nat) (x1 : (List String))
  | rename (x0 : Nat) (x1 : Query)
  | derive (x0 : Nat) (x1 : (List NamedExpr))
  | «sort» (x0 : Nat) (x1 : (List Order))
  | limit (x0 : Nat) (x1 : Nat)
  | distinct (x0 : Nat)
  | dedupe (x0 : Nat) (x1 : (List String))
  | join (x0 : Kind) (x1 : Nat) (x2 : Nat) (x3 : (List String))
  | union (x0 : Nat) (x1 : Nat)
  | summarize (x0 : Nat) (x1 : (List String)) (x2 : (List NamedAgg))
  | window (x0 : Nat) (x1 : (List String)) (x2 : (List Order)) (x3 : (List NamedWin))
  | wider (x0 : Nat) (x1 : String) (x2 : String) (x3 : (List String))
  | longer (x0 : Nat) (x1 : (List String)) (x2 : String) (x3 : String)
  | redact (x0 : Nat) (x1 : (List String))
  | pseudonymize (x0 : Nat) (x1 : String) (x2 : String) (x3 : Nat)
  | groups (x0 : Nat) (x1 : Nat) (x2 : String) (x3 : Mode)
  | cells (x0 : Nat) (x1 : Nat) (x2 : String) (x3 : (List String))
  | shuffle (x0 : Nat)
  | declassify (x0 : Nat) (x1 : String) (x2 : String)
  deriving Repr, BEq

structure Plan where
  ty : TableTy
  op : Op
  deriving Repr, BEq

inductive Fake where
  | rows (x0 : Nat) (x1 : (List (List Expr)))
  | pages (x0 : Nat) (x1 : (List String))
  | secret (x0 : String) (x1 : String)
  deriving Repr, BEq

inductive Assertion where
  | «assert» (x0 : Expr)
  | equal (x0 : Nat) (x1 : (List (List Expr)))
  deriving Repr, BEq

structure Test where
  title : String
  fakes : (List Fake)
  assertions : (List Assertion)
  deriving Repr, BEq

structure Program where
  tags : TagSet
  sources : (List Source)
  plans : (List Plan)
  sinks : (List Sink)
  tests : (List Test)
  deriving Repr, BEq

inductive Target where
  | file (x0 : String)
  | db (x0 : String) (x1 : String)
  deriving Repr, DecidableEq

inductive Grant where
  | allowRead (x0 : Target) (x1 : TagSet)
  | allowWrite (x0 : Target) (x1 : TagSet)
  | allowExport (x0 : Target) (x1 : TagSet)
  | allowHttps (x0 : String) (x1 : String) (x2 : (Option String)) (x3 : (List String)) (x4 : TagSet)
  | allowSecret (x0 : String)
  deriving Repr, DecidableEq

structure Context where
  minimum : Nat
  forbidManual : Bool
  exportEnabled : Bool
  grants : (List Grant)
  approvals : (List Approval)
  coarser : (List Domain)
  deriving Repr, DecidableEq

structure MacEntry where
  key : String
  version : Nat
  field : String
  value : Value
  digest : Digest
  deriving Repr, BEq

inductive Record where
  | row (x0 : (List Value))
  | invalid (x0 : String) (x1 : String)
  deriving Repr, BEq

structure Page where
  records : (List Record)
  metadata : PageMeta
  deriving Repr, BEq

inductive Input where
  | rowsInput (x0 : Nat) (x1 : (List Record))
  | pagesInput (x0 : Nat) (x1 : (List Page))
  deriving Repr, BEq

structure Environment where
  inputs : (List Input)
  permutations : (List Permutation)
  macs : (List MacEntry)
  deriving Repr, BEq

structure Request where
  program : Program
  context : Context
  live : Environment
  tests : (List Environment)
  deriving Repr, BEq

structure Intent where
  sink : Nat
  rows : (List (List Value))
  deriving Repr, BEq

inductive Result where
  | ok (x0 : (List Bag)) (x1 : (List RequestEvent)) (x2 : (List Intent)) (x3 : (List Bool))
  | error (x0 : Code) (x1 : Label)
  deriving Repr, BEq

end DanaCore
