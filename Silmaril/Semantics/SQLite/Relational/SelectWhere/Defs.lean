module

public import Silmaril.Semantics.SQLite.Relational.Value.Defs
public import Silmaril.Semantics.SQLite.Relational.Observation.Defs
public import Silmaril.Semantics.Relational.Query.Result
public import Silmaril.Prelude.ManyValued.Defs
public import Mathlib.Data.Multiset.Defs

/-!
# SELECT-WHERE commuting-diagram core

This module owns a small executable SQLite `SELECT … WHERE …` fragment used to
state reusable commuting diagrams. It is intentionally above the catalog,
pager and runtime layers: a resolver supplies scoped column references, ordered
labels and input rows; this module evaluates that already-resolved footprint.

The supported fragment has typed single-table references, typed qualified
references for a general FROM footprint, a two-table surface, SQL NULL and
three-valued filtering, ordered column labels (including duplicates),
duplicate-preserving bag rows when no ordering theorem fixes a sequence, and
scalar behavior parameterized by a `FunctionMeanings` record. A checked
fixture/reference profile is provided for a narrow set of `typeof/1`, lazy
`ifnull/2`, `length/1`, equality and truthiness cases; it is not a global
SQLite fidelity claim.

Observation boundary: `Full.success` returns an `Answer` only for `.done a`.
Rejects, defined errors, prefixes and aborts return `none`; UB is a separate
layer, not a `Full` case. Thus zero result rows and one row containing SQL NULL
are distinct successful answers, while non-success observations do not
masquerade as empty answers.

Logical-catalog lifting boundary: commit
`3759c4258554b93fd183c99a288abcbbd0eeafd7` (`SqliteSession.LogicalCatalog`)
records the finite-data checkpoint for proofs coming from bytes:
`ImmutableSnapshot.ofBytes`, `readTable`, `materialize`, and a `rootRows`
witness. This module does not import that tool module; a resolver supplies those
success hypotheses through `LogicalCatalogAdequacy` / `ResolverFootprint` before
using the commuting diagrams below.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.SelectWhere

open Silmaril.SQLite.Relational (SqlValue StorageClass Text)
open Silmaril.Relational (ResultRows)

/-- SQL three-valued truth values in their truth order,
`FALSE < UNKNOWN < TRUE`.  The carrier is the shared strong Kleene `K3` carrier
from `Silmaril.Prelude.ManyValued.Defs`; SQL truth admission from values remains
a separate evaluator/profile concern below. -/
abbrev SqlTruth := Silmaril.Logic.ManyValued.K3

namespace SqlTruth

/-- Compatibility name for SQL `FALSE`, the bottom of the truth order. -/
abbrev isFalse : SqlTruth := Silmaril.Logic.ManyValued.K3.ff

/-- Compatibility name for SQL `UNKNOWN`, the middle truth value. -/
abbrev isUnknown : SqlTruth := Silmaril.Logic.ManyValued.K3.unknown

/-- Compatibility name for SQL `TRUE`, the top of the truth order. -/
abbrev isTrue : SqlTruth := Silmaril.Logic.ManyValued.K3.tt

/-- SQL negation: the shared strong Kleene involution fixing `UNKNOWN`. -/
abbrev not : SqlTruth → SqlTruth := Silmaril.Logic.ManyValued.K3.neg

/-- SQL conjunction as meet in the truth order. -/
abbrev and : SqlTruth → SqlTruth → SqlTruth := Silmaril.Logic.ManyValued.K3.conj

/-- SQL disjunction as join in the truth order. -/
abbrev or : SqlTruth → SqlTruth → SqlTruth := Silmaril.Logic.ManyValued.K3.disj

/-- SQL result value for a truth value: `1`, `0`, or `NULL`. -/
def toSqlValue : SqlTruth → SqlValue
  | .tt => .integer 1
  | .ff => .integer 0
  | .unknown => .null

/-- The three SQL truth values, in truth order. -/
def values : List SqlTruth := [.isFalse, .isUnknown, .isTrue]

end SqlTruth

/-- Errors of the checked evaluator. They are semantic failures of this
fragment, not native SQLite process exits. -/
inductive EvalError where
  | truthUnsupported (value : SqlValue)
  | equalUnsupported (left right : SqlValue)
  | lengthUnsupported (value : SqlValue)
  deriving DecidableEq

/-- Parameterized meanings for the scalar operations used by this fragment.
`ifnull2` receives its second operand as a thunk, so profiles can be lazy. -/
structure FunctionMeanings where
  truthOfValue : SqlValue → Except EvalError SqlTruth
  equal : SqlValue → SqlValue → Except EvalError SqlTruth
  typeof1 : SqlValue → SqlValue
  ifnull2 : SqlValue → (Unit → Except EvalError SqlValue) → Except EvalError SqlValue
  length1 : SqlValue → Except EvalError SqlValue

/-- SQLite storage-class spelling returned by `typeof/1` in the fixed profile. -/
def typeofName : SqlValue → String
  | .null => "null"
  | .integer _ => "integer"
  | .real _ => "real"
  | .text _ => "text"
  | .blob _ => "blob"

/-- The REAL bit pattern for `1.0`, used only by the checked fixture profile. -/
def realOneBits : UInt64 := 0x3ff0000000000000

/-- The REAL bit patterns SQLite treats as numeric zero in the checked fixture profile. -/
def realZeroBits : List UInt64 := [0x0000000000000000, 0x8000000000000000]

/-- Narrow Boolean interpretation used by the checked reference profile. REAL
values already exclude raw NaN bits (`SqlValue.ofRealBits` maps SQLite input NaN
to SQL NULL). Text truthiness is admitted only for the pinned numeric UTF-8 text
literals exercised by this slice; other text/blob cases are unsupported rather
than exposed as false SQLite answers. -/
def checkedTruthOfValue : SqlValue → Except EvalError SqlTruth
  | .null => .ok .isUnknown
  | .integer 0 => .ok .isFalse
  | .integer _ => .ok .isTrue
  | .real real => .ok (if real.bits ∈ realZeroBits then .isFalse else .isTrue)
  | value@(.text text) =>
      if text == Text.utf8 "0" then .ok .isFalse
      else if text == Text.utf8 "1" then .ok .isTrue
      else .error (.truthUnsupported value)
  | value@(.blob _) => .error (.truthUnsupported value)

/-- Text equality admitted by the checked reference profile: canonical UTF-8
inputs compared bytewise, with no affinity or collation modeling. Other text
encodings and invalid UTF-8 are unsupported rather than treated as unequal. -/
def checkedTextEqual (left right : Text) : Option SqlTruth :=
  match left, right with
  | ⟨.utf8, leftBytes⟩, ⟨.utf8, rightBytes⟩ =>
      match String.fromUTF8? leftBytes, String.fromUTF8? rightBytes with
      | some _, some _ => some (if leftBytes == rightBytes then .isTrue else .isFalse)
      | _, _ => none
  | _, _ => none

/-- Narrow equality for the checked reference profile. It covers the typed
cases used by the standalone SELECT fixtures plus the pinned `1 = 1.0` and
`1 = '1'` regressions. Text/text comparison is only canonical UTF-8 bytewise
comparison, with no affinity/collation; other profile-sensitive comparisons are
unsupported. -/
def checkedEqual : SqlValue → SqlValue → Except EvalError SqlTruth
  | .null, _ | _, .null => .ok .isUnknown
  | .integer left, .integer right => .ok (if left == right then .isTrue else .isFalse)
  | .integer 1, .real real | .real real, .integer 1 =>
      .ok (if real.bits == realOneBits then .isTrue else .isFalse)
  | .integer _, .text _ | .text _, .integer _ => .ok .isFalse
  | left@(.text leftText), right@(.text rightText) =>
      match checkedTextEqual leftText rightText with
      | some truth => .ok truth
      | none => .error (.equalUnsupported left right)
  | .blob left, .blob right => .ok (if left == right then .isTrue else .isFalse)
  | left, right => .error (.equalUnsupported left right)

/-- Narrow `length/1`: NULL, BLOB byte length, and well-formed UTF-8 text
character count before the first NUL. Invalid UTF-8, UTF-16 and numeric
formatting are outside this profile. -/
def checkedLength1 : SqlValue → Except EvalError SqlValue
  | .null => .ok .null
  | .blob bytes => .ok (.integer (Int64.ofInt (Int.ofNat bytes.size)))
  | value@(.text ⟨.utf8, bytes⟩) =>
      match String.fromUTF8? bytes with
      | some string => .ok (.integer (Int64.ofInt (Int.ofNat (string.toList.takeWhile (· != '\x00')).length)))
      | none => .error (.lengthUnsupported value)
  | value => .error (.lengthUnsupported value)

/-- A named meanings package plus the stability obligation a resolver/runtime
adapter must discharge when it reuses meanings across both sides of a diagram. -/
structure StableMeanings where
  meanings : FunctionMeanings
  stable : Prop := True

/-- Checked fixture/reference scalar profile for this first fragment. It is
pinned against selected SQLite 3.54.1 observations but deliberately narrow:
unsupported profile-sensitive cases return `EvalError` rather than false SQLite
answers. REAL values are the repository `SqlValue.real` values (hence non-NaN),
and admitted text equality is canonical UTF-8 bytewise comparison without
affinity/collation/input-conversion semantics. -/
def checkedReferenceProfile : FunctionMeanings where
  truthOfValue := checkedTruthOfValue
  equal := checkedEqual
  typeof1 := fun value => .text (Text.utf8 (typeofName value))
  ifnull2 := fun first second => if first == .null then second () else .ok first
  length1 := checkedLength1

inductive Expr (Ref : Type) where
  | lit (value : SqlValue)
  | col (ref : Ref)
  | eq (left right : Expr Ref)
  | not (inner : Expr Ref)
  | and (left right : Expr Ref)
  | or (left right : Expr Ref)
  | typeof1 (arg : Expr Ref)
  | ifnull2 (first second : Expr Ref)
  | length1 (arg : Expr Ref)

namespace Expr

variable {Ref Ref' : Type}

def mapRef (f : Ref → Ref') : Expr Ref → Expr Ref'
  | .lit value => .lit value
  | .col ref => .col (f ref)
  | .eq left right => .eq (left.mapRef f) (right.mapRef f)
  | .not inner => .not (inner.mapRef f)
  | .and left right => .and (left.mapRef f) (right.mapRef f)
  | .or left right => .or (left.mapRef f) (right.mapRef f)
  | .typeof1 arg => .typeof1 (arg.mapRef f)
  | .ifnull2 first second => .ifnull2 (first.mapRef f) (second.mapRef f)
  | .length1 arg => .length1 (arg.mapRef f)

def eval (meanings : FunctionMeanings) (lookup : Ref → SqlValue) :
    Expr Ref → Except EvalError SqlValue
  | .lit value => .ok value
  | .col ref => .ok (lookup ref)
  | .eq left right => do
      let leftValue ← left.eval meanings lookup
      let rightValue ← right.eval meanings lookup
      let truth ← meanings.equal leftValue rightValue
      return truth.toSqlValue
  | .not inner => do
      let value ← inner.eval meanings lookup
      let truth ← meanings.truthOfValue value
      return truth.not.toSqlValue
  | .and left right => do
      let leftValue ← left.eval meanings lookup
      let rightValue ← right.eval meanings lookup
      let leftTruth ← meanings.truthOfValue leftValue
      let rightTruth ← meanings.truthOfValue rightValue
      return (leftTruth.and rightTruth).toSqlValue
  | .or left right => do
      let leftValue ← left.eval meanings lookup
      let rightValue ← right.eval meanings lookup
      let leftTruth ← meanings.truthOfValue leftValue
      let rightTruth ← meanings.truthOfValue rightValue
      return (leftTruth.or rightTruth).toSqlValue
  | .typeof1 arg => do
      let value ← arg.eval meanings lookup
      return meanings.typeof1 value
  | .ifnull2 first second => do
      let firstValue ← first.eval meanings lookup
      meanings.ifnull2 firstValue (fun _ => second.eval meanings lookup)
  | .length1 arg => do
      let value ← arg.eval meanings lookup
      meanings.length1 value

end Expr

/-- Projection evaluation keeps output columns ordered. -/
def evalProjection {Ref : Type} (meanings : FunctionMeanings) (lookup : Ref → SqlValue) :
    List (Expr Ref) → Except EvalError (List SqlValue)
  | [] => .ok []
  | expr :: rest => do
      let value ← expr.eval meanings lookup
      let values ← evalProjection meanings lookup rest
      return value :: values

structure QualifiedRef (sizes : List Nat) where
  tableIndex : Fin sizes.length
  columnIndex : Fin (sizes.get tableIndex)

/-- Qualified lookup into a resolved product row. `.null` is a malformed-footprint
fallback; catalog adequacy makes it unreachable. -/
def lookupQualified (productRow : List (List SqlValue)) (sizes : List Nat)
    (ref : QualifiedRef sizes) : SqlValue :=
  match productRow[ref.tableIndex.val]? with
  | some row => row.getD ref.columnIndex.val .null
  | none => .null

def lookupSingle {width : Nat} (row : List SqlValue) (ref : Fin width) : SqlValue :=
  row.getD ref.val .null

abbrev TwoRef (leftWidth rightWidth : Nat) := Fin leftWidth ⊕ Fin rightWidth

def lookupTwo {leftWidth rightWidth : Nat} (leftRow rightRow : List SqlValue) :
    TwoRef leftWidth rightWidth → SqlValue
  | .inl ref => leftRow.getD ref.val .null
  | .inr ref => rightRow.getD ref.val .null

/-- Successful SELECT answer: ordered column labels (including duplicates) and
row observations. Use `.bag` unless a separate ordering theorem fixes a
sequence including ties. -/
abbrev Answer := List String × ResultRows (List SqlValue)

namespace Answer

def labels (answer : Answer) : List String := answer.1

def rows (answer : Answer) : ResultRows (List SqlValue) := answer.2

def ofRows (labels : List String) (rows : List (List SqlValue)) : Answer :=
  (labels, .bag (rows : Multiset (List SqlValue)))

def ofOrderedRows (labels : List String) (rows : List (List SqlValue)) : Answer :=
  (labels, .ordered rows)

end Answer

abbrev Result := Except EvalError Answer

/-- Full observations at this layer. UB is intentionally separate: there is no
UB constructor here. -/
inductive Full where
  | done (answer : Answer)
  | reject (reason : String)
  | error (error : EvalError)
  | prefix (labels : List String) (rows : List (List SqlValue))
  | abort (reason : String)

namespace Full

/-- Successful completed observations expose their whole answer. Everything
else returns `none`; in particular, failure is not confused with an empty
successful answer. -/
def success : Full → Option Answer
  | .done answer => some answer
  | .reject _ => none
  | .error _ => none
  | .prefix _ _ => none
  | .abort _ => none

end Full

/-- View the total evaluator result as a full observation. -/
def Result.toFull : Result → Full
  | .ok answer => .done answer
  | .error error => .error error

/-- Logical-catalog success evidence needed to lift parsed bytes into a
resolved footprint. These fields correspond to the checkpoint documented in
`tests/formats/sqlite-immutable/README.md` at commit
`3759c4258554b93fd183c99a288abcbbd0eeafd7`. Catalog success alone is not a
SELECT completion theorem. -/
structure LogicalCatalogAdequacy where
  ofBytesSuccess : Prop
  readTableSuccess : Prop
  materializeSuccess : Prop
  rootRowsWitness : Prop

/-- A resolved scalar meaning is keyed by name and arity; integration proofs
must preserve every key the query can call. -/
structure FunctionKey where
  name : String
  arity : Nat
  deriving DecidableEq

/-- Integration contract for moving from parsed AST + bindings to this local
evaluator. It records the obligations that are deliberately outside the
standalone commuting proof: fixed bindings, complete resolved function footprint,
evaluator locality, preserved meanings, and actual SELECT completion. -/
structure ResolvedFootprint where
  bindingsFixed : Prop
  functions : List FunctionKey
  functionsComplete : Prop
  evaluatorLocal : Prop
  preservedMeanings : Prop
  selectCompleted : Prop

/-- The observation extension used by read-only SQLite SELECT proofs. The file
snapshot stays in `F`; queries are `AST × Inputs`. -/
abbrev SelectExt (F AST Inputs : Type*) := Ext F (AST × Inputs) Answer

/-- Admitted parser query translation for `Q = AST × Inputs`. -/
def admittedTranslation {Raw AST Inputs : Type*} (parse : Raw → Option AST) :
    Ext.Admitted parse × Inputs → AST × Inputs :=
  Prod.map (Ext.parsed parse) id

/-- Pull a parsed-AST observation relation back to admitted raw syntax while
keeping bindings/inputs fixed. -/
def admitted {F Raw AST Inputs : Type*} (parse : Raw → Option AST)
    (sem : SelectExt F AST Inputs) : Ext F (Ext.Admitted parse × Inputs) Answer :=
  Ext.reindex id (admittedTranslation parse) sem

structure Select1 (width : Nat) where
  labels : List String
  projection : List (Expr (Fin width))
  predicate : Expr (Fin width)

structure SelectN where
  sizes : List Nat
  labels : List String
  projection : List (Expr (QualifiedRef sizes))
  predicate : Expr (QualifiedRef sizes)

structure Select2 (leftWidth rightWidth : Nat) where
  labels : List String
  projection : List (Expr (TwoRef leftWidth rightWidth))
  predicate : Expr (TwoRef leftWidth rightWidth)

def ref1N {width : Nat} (col : Fin width) : QualifiedRef [width] :=
  { tableIndex := ⟨0, Nat.zero_lt_one⟩, columnIndex := col }

def ref2N {leftWidth rightWidth : Nat} : TwoRef leftWidth rightWidth → QualifiedRef [leftWidth, rightWidth]
  | .inl col => { tableIndex := ⟨0, by simp⟩, columnIndex := col }
  | .inr col => { tableIndex := ⟨1, by simp⟩, columnIndex := col }

def lift1N {width : Nat} (q : Select1 width) : SelectN where
  sizes := [width]
  labels := q.labels
  projection := q.projection.map (Expr.mapRef ref1N)
  predicate := q.predicate.mapRef ref1N

def lift2N {leftWidth rightWidth : Nat} (q : Select2 leftWidth rightWidth) : SelectN where
  sizes := [leftWidth, rightWidth]
  labels := q.labels
  projection := q.projection.map (Expr.mapRef ref2N)
  predicate := q.predicate.mapRef ref2N

def evalEnvs {Ref : Type} (meanings : FunctionMeanings)
    (projection : List (Expr Ref)) (predicate : Expr Ref) :
    List (Ref → SqlValue) → Except EvalError (List (List SqlValue))
  | [] => .ok []
  | lookup :: rest => do
      let keep ← predicate.eval meanings lookup
      let tail ← evalEnvs meanings projection predicate rest
      let truth ← meanings.truthOfValue keep
      if truth = .isTrue then
        let row ← evalProjection meanings lookup projection
        return row :: tail
      else
        return tail

def evalSelect1 {width : Nat} (meanings : FunctionMeanings)
    (q : Select1 width) (table : List (List SqlValue)) : Result := do
  let rows ← evalEnvs meanings q.projection q.predicate (table.map fun row => lookupSingle row)
  return Answer.ofRows q.labels rows

def evalSelectN (meanings : FunctionMeanings)
    (q : SelectN) (inputRows : List (List (List SqlValue))) : Result := do
  let rows ← evalEnvs meanings q.projection q.predicate
    (inputRows.map fun productRow => lookupQualified productRow q.sizes)
  return Answer.ofRows q.labels rows

def productRows2 (left right : List (List SqlValue)) : List (List (List SqlValue)) :=
  (left.product right).map fun pair => [pair.1, pair.2]

def evalSelect2 {leftWidth rightWidth : Nat} (meanings : FunctionMeanings)
    (q : Select2 leftWidth rightWidth) (left right : List (List SqlValue)) : Result := do
  let rows ← evalEnvs meanings q.projection q.predicate
    ((left.product right).map fun pair => lookupTwo pair.1 pair.2)
  return Answer.ofRows q.labels rows

/-- Resolver output consumed by this layer. `adequate` is the hook needed to
lift parsed SQLite bytes or a parsed database into these typed rows. -/
structure ResolverFootprint where
  query : SelectN
  inputRows : List (List (List SqlValue))
  /-- Complete resolved local-evaluator footprint for this SELECT. -/
  resolved : ResolvedFootprint
  /-- Optional logical-catalog evidence when this footprint comes from parsed
  SQLite bytes through `SqliteSession.LogicalCatalog`. -/
  logicalCatalog : Option LogicalCatalogAdequacy := none
  adequate : Prop := True

/-- Ordered extensions (`ORDER BY`, windows and `LIMIT`) require a separate
ordered-row result and are not discharged by the bag theorems here. -/
inductive OrderedCase where
  | orderBy | window | limit
  deriving DecidableEq, Repr

end Silmaril.SQLite.Relational.SelectWhere
