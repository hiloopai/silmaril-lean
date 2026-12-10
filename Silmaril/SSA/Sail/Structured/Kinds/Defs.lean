module

public import Init.Data.List

/-!
# Sail 2017 initial kind environment

This is the printed table in Gray et al., March 15, 2017, §4.1.1 (p. 15).
See [the profile](../../../../../docs/projects/systems/sail/sail-2017-kinds.md) for the
boundary with numeric constraints, type resolution and later Sail versions.
-/

@[expose] public section

namespace Silmaril.Sail.Structured.Kinds2017

/-- Signature tags from §4.6. In particular, `nat` here names the *kind*
of numeric expressions, independently of how their values are represented. -/
inductive BaseKind where
  | type | nat | order | effect
  deriving DecidableEq, Repr

/-- Each entry lists the argument kinds in order. All results have kind
`Type`. A nullary entry denotes a type name, including abbreviations. -/
def initialKindEnv : List (String × List BaseKind) :=
  [ ("unit", []), ("bit", []), ("string", []),
    ("list", [.type]), ("reg", [.type]), ("register", [.type]),
    ("range", [.nat, .nat]), ("vector", [.nat, .nat, .order, .type]),
    ("atom", [.nat]), ("option", [.type]),
    ("bool", []), ("nat", []), ("int", []),
    ("uint8", []), ("uint16", []), ("uint32", []), ("uint64", []) ]

/-- Unknown names return `none`. A nullary constructor returns `some []`. -/
def signature (name : String) : Option (List BaseKind) :=
  initialKindEnv.lookup name

variable {α : Type}

/-- All positions must be accounted for, each with a derivation in the
caller's kind judgment. That judgment may close over a parameter context. -/
inductive ArgsKinded (hasKind : α → BaseKind → Prop) : List α → List BaseKind → Prop where
  | nil : ArgsKinded hasKind [] []
  | cons {a k args ks} : hasKind a k → ArgsKinded hasKind args ks →
      ArgsKinded hasKind (a :: args) (k :: ks)

/-- A fully applied builtin has kind `Type` by a row of the printed table. -/
def Kinded (hasKind : α → BaseKind → Prop) (name : String) (args : List α) : Prop :=
  ∃ ks, (name, ks) ∈ initialKindEnv ∧ ArgsKinded hasKind args ks

/-- Check an application using the caller's partial argument classifier.
Keep failed classifications in place so an unbound argument cannot disappear. -/
def checkKind (classify : α → Option BaseKind) (name : String) (args : List α) : Bool :=
  match signature name with
  | none => false
  | some ks => decide (args.map classify = ks.map some)

end Silmaril.Sail.Structured.Kinds2017
