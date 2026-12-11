module

public import Silmaril.Semantics.SQLite.ReadOnly.Defs
public import Silmaril.Semantics.SQLite.Relational.Value.Thms

/-!
# Project read-only profile for SQLite 3.54.1

See docs/projects/databases/sqlite-readonly-guards.md for the pinned sources, units
and adapter obligations. All observations below must be supplied by trusted
code for one connection, snapshot and statement.
-/

@[expose] public section

namespace Silmaril.SQLite.ReadOnly.Fixed

open Silmaril.SQLite.Relational (SqlValue)

/-- Resolved canonical lowercase name and actual number of arguments. -/
structure Signature where
  name : String
  arity : Nat
  deriving DecidableEq, Repr

/-- The 13 rows in security.html §1.1, using the 3.54.1 API names. -/
inductive Resource where
  | length | sqlLength | column | exprDepth | parserDepth | compoundSelect
  | vdbeOp | functionArg | attached | likePatternLength | variableNumber
  | triggerDepth | schema
  deriving DecidableEq, Repr

def securityCap : Resource → Nat
  | .length => 1000000
  | .sqlLength => 100000
  | .column | .parserDepth | .schema => 100
  | .exprDepth | .variableNumber | .triggerDepth => 10
  | .compoundSelect => 3
  | .vdbeOp => 25000
  | .functionArg => 8
  | .attached => 0
  | .likePatternLength => 50

/-- Pure thunks keep the second argument of ifnull lazy. `none` means outside
coverage or unsuccessful evaluation. `some .null` is a successful SQL NULL. -/
abbrev Meaning := List (Unit → Option SqlValue) → Option SqlValue

def typeOf : Meaning
  | [arg] => do
    let v ← arg ()
    return .text (.utf8 (match v.storageClass with
      | .null => "null" | .integer => "integer" | .real => "real"
      | .text => "text" | .blob => "blob"))
  | _ => none

def ifNull : Meaning
  | [x, y] => do
    match ← x () with
    | .null => y ()
    | v => some v
  | _ => none

/-- Only well-formed UTF-8, blobs and NULL. The byte cap keeps the conversion
to signed 64-bit exact. Numeric formatting and UTF-16 are outside coverage. -/
def length : Meaning
  | [arg] => do
    match ← arg () with
    | .null => some .null
    | .blob b =>
      guard (b.size ≤ securityCap .length)
      return .integer (Int64.ofNat b.size)
    | .text ⟨.utf8, b⟩ =>
      guard (b.size ≤ securityCap .length)
      let s ← String.fromUTF8? b
      return .integer (Int64.ofNat (s.toList.takeWhile (· != '\x00')).length)
    | _ => none
  | _ => none

/-- Project choices, independent of SQLite function flags. Reject overrides
before lookup. Unknown names, aliases and other arities have no entry. -/
def core : Env Signature Meaning
  | ⟨"typeof", 1⟩ => some typeOf
  | ⟨"length", 1⟩ => some length
  | ⟨"ifnull", 2⟩ => some ifNull
  | _ => none

/-- Required effective settings during untrusted query execution. -/
structure Settings where
  version : Nat
  readOnly : Bool
  defensive : Bool
  trustedSchema : Bool
  triggers : Bool
  views : Bool
  loadExtension : Bool
  attachWrite : Bool
  attachCreate : Bool
  queryOnly : Bool
  cellSizeCheck : Bool
  mmapBytes : Nat
  deriving DecidableEq, Repr

def required : Settings where
  version := 3054001
  readOnly := true
  defensive := true
  trustedSchema := false
  triggers := false
  views := false
  loadExtension := false
  attachWrite := false
  attachCreate := false
  queryOnly := true
  cellSizeCheck := true
  mmapBytes := 0

/-- Resolved actions, richer than the C authorizer. `readMain` means an
approved ordinary table read. Map every other action or unknown dependency
(including virtual tables, custom collations and schema code) to `unsupported`. -/
inductive Action where
  | select | readMain | scalar (key : Signature) | unsupported
  deriving DecidableEq, Repr

structure Audit where
  settings : Settings
  readback : Resource → Nat
  actions : List Action

def Audit.admitted (a : Audit) : Prop :=
  a.settings = required ∧ (∀ k, a.readback k = securityCap k) ∧
  .select ∈ a.actions ∧ .unsupported ∉ a.actions

universe u v w
variable {F : Type u} {Q : Type v} {R : Type w}

def uses (audit : F → Q → Audit) (f : F) (q : Q) (k : Signature) : Prop :=
  .scalar k ∈ (audit f q).actions

/-- The evaluator must use the supplied meanings for every resolved call.
The audit must cover the whole resolved SELECT. Measurements and integrity
evidence must belong to this same execution and snapshot. -/
def success (sql : Env Signature Meaning → Relation F Q R) (audit : F → Q → Audit)
    (measure : F → Q → R → Resource → Nat) (evidence : F → Check → Prop) :
    Relation F Q R :=
  guarded (restricted sql (uses audit) measure evidence core
    (fun k => some (securityCap k)) (some .quick))
    (fun f q _ => (audit f q).admitted)

end Silmaril.SQLite.ReadOnly.Fixed
