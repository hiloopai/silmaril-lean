module

public import Silmaril.Formats.JsonWire.Ast.Defs
public import Silmaril.Formats.Json.RawPath.Defs

/-!
# Single-value paths into wire JSON

A path is a flat list of zero-based array indices and object keys.
`open scoped Silmaril.Formats.JsonWire.Path` enables mixed literals such as
`([3, "hello", 5] : Silmaril.Formats.JsonWire.Path.Steps)`.

The wire AST retains member order, duplicates, UTF-16 code units, and exact
decimal payloads for RFC JSON. A String key is encoded with `stringUnits`
and compared by code-unit equality, without Unicode normalization. Keys
containing unpaired surrogates can survive in the AST but cannot be expressed
by a String step.

Lookup starts from a value. A path selects at most one node. Wildcards, filters,
and other multi-result selectors require a separate query interface.
-/

@[expose] public section

namespace Silmaril.Formats.JsonWire.Path

abbrev Step := JsonStep
abbrev Steps := JsonPath

/-- Lower String keys to exact UTF-16 units for raw lookup or path metadata. -/
def toUnits (steps : Steps) : KeyedJsonPath Units :=
  steps.map (RawJsonPath.mapStep stringUnits)

scoped instance (i : Nat) : OfNat Step i where
  ofNat := .index i

scoped instance : Coe String Step where
  coe := .key

/-- A reached object has more than one member with the requested name. -/
inductive LookupError where
  | duplicateKey (name : String)
  deriving DecidableEq, Repr

variable {N : Type}

/-- A successful edge selects an array entry or the sole member with the given key. -/
inductive StepReaches : Ast N → Step → Ast N → Prop where
  | index {items : Syn N .arr} {i : Nat} {child : Ast N}
      (h : items.toList[i]? = some child) : StepReaches (.list items) (.index i) child
  | key {entries : Syn N .obj} {name : String} {units : Units} {child : Ast N}
      (h : entries.toEntries.filter (fun e => e.1 == stringUnits name) = [(units, child)]) :
      StepReaches (.map entries) (.key name) child

/-- A successful path composes edges, with the empty path staying at the root. -/
inductive Reaches : Ast N → Steps → Ast N → Prop where
  | nil (root : Ast N) : Reaches root [] root
  | cons {root child target : Ast N} {step : Step} {rest : Steps}
      (edge : StepReaches root step child) (tail : Reaches child rest target) :
      Reaches root (step :: rest) target

/-- Wrong container kinds, absent keys, and out-of-range indices give `.ok none`.
Duplicate matches at the requested key give `.error`. -/
def resolveStep : Ast N → Step → Except LookupError (Option (Ast N)) :=
  RawJsonPath.resolveStepBy stringUnits LookupError.duplicateKey

/-- Follow the path from the root, stopping at the first missing step or error.
Present JSON null is `.ok (some (.scalar none))`. Parse errors belong to the
reader, which runs before this operation. -/
def resolve (root : Ast N) : Steps → Except LookupError (Option (Ast N)) :=
  RawJsonPath.resolveBy stringUnits LookupError.duplicateKey root

/-- Project to successful values, discarding the distinction between a path
error and absence. Use `resolve` when that distinction matters. -/
def get? (root : Ast N) (steps : Steps) : Option (Ast N) :=
  match resolve root steps with
  | .ok result => result
  | .error _ => none

/-- Supply a value for absence. Return a reached value, including JSON null,
or propagate a lookup error. The fallback is returned directly. -/
def getD (root : Ast N) (steps : Steps) (fallback : Ast N) : Except LookupError (Ast N) :=
  (resolve root steps).map (·.getD fallback)

end Silmaril.Formats.JsonWire.Path
