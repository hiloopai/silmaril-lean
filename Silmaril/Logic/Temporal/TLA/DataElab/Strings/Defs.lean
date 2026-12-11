module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Strings.Defs
public import Silmaril.Logic.Temporal.TLA.DataElab.Collections.Tagged
public import Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! Source interpretation of string literals and the builtin `STRING`.

String literals lower in the ordinary collection profile to the decoded
string, with `Value.string`, as before. This opt-in profile also lowers the
builtin `STRING` as a nullary primitive at its builtin binding, interpreted
as `Seq(Char)` over a caller-chosen repertoire. Every other builtin, and every
other profile, keeps its fixed lowering, where `STRING` is unsupported.

`Checked.literal` admits a definition whose lowered body is one string
literal and whose decoded characters are all in the repertoire. See
`docs/projects/logic/tla-strings.md`. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Strings

open Resolution Data.Tagged
open DataElab.Tagged (Policy CollectionPolicy)

universe u

@[expose] public section

/-- The resolver's binding for the builtin `STRING`. -/
def stringName : Name := .ident "STRING"
def stringId : BindingId := .builtin stringName

/-- Only `STRING` is external, with no arguments. -/
def signature : ExternalSignature := fun id => if id = stringId then some 0 else none

theorem stringId_admitted : signature stringId = some 0 := by simp [signature]

/-- The lowered `STRING`. -/
def stringSet : Term signature .collections := .external stringId 0 stringId_admitted []

abbrev Expr := Term signature .collections

/-- A registry resolved from the caller's modules. -/
structure Checked where
  private mk ::
  registry : CheckedRegistry

inductive Diagnostic where
  | lowering (diagnostic : Endpoints.Diagnostic)
  /-- The definition's lowered body is not a single string literal. -/
  | notLiteral (id : BindingId)
  /-- The decoded literal has a character outside the repertoire, at this
  position counted from zero. -/
  | outsideRepertoire (id : BindingId) (index : Nat) (char : Char)
  deriving DecidableEq, Repr

/-- A definition whose checked body is one admitted string literal. -/
structure Literal (repertoire : Repertoire) where
  expr : CheckedExpr signature .collections
  value : String
  lowered : expr.term = .string rfl value
  admitted : repertoire.firstOutside value = none

end

public def resolve (inputs : Registry) (root : ModuleId) : Except Resolution.Diagnostic Checked := do
  return ⟨← resolveWith .namedFunctionInstanceSyntax inputs root⟩

/-- Select a closed constant- or state-level definition with the ordinary
collection lowering, except that `STRING` lowers to the external nullary
application at `stringId`. -/
public def Checked.lowerState (checked : Checked) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature .collections) :=
  Endpoints.lowerStateIn checked.registry [] signature .collections maxDepth id
    { primitiveBuiltin := (· == stringName) }

/-- Admit a definition whose lowered body is a string literal with every
decoded character in `repertoire`. The first character outside it is reported. -/
public def Checked.literal (checked : Checked) (repertoire : Repertoire) (maxDepth : Nat)
    (id : BindingId) : Except Diagnostic (Literal repertoire) := do
  let expr ← (checked.lowerState maxDepth id).mapError .lowering
  match lowered : expr.term with
  | .string _ value =>
    match admitted : repertoire.firstOutside value with
    | none => return ⟨expr, value, lowered, admitted⟩
    | some (index, char) => throw (.outsideRepertoire id index char)
  | _ => throw (.notLiteral id)

/-- `STRING` as `Seq(Char)` over the repertoire, at any arity the signature admits. -/
@[expose] public noncomputable def strings (repertoire : Repertoire) (arity : Nat) : Primitive Value.{u} arity where
  apply _ := .set (SetData.strings repertoire)
  spec _ result := result = .set (SetData.strings repertoire)
  sound _ _ := rfl

@[expose] public noncomputable def external (repertoire : Repertoire) : ExternalInterpretation Value.{u} signature :=
  fun _ arity _ => strings repertoire arity

/-- Evaluate a lowered term with the tagged collection and Boolean adapters. -/
@[expose] public noncomputable def eval (policy : Policy.{u}) (collection : CollectionPolicy.{u})
    (repertoire : Repertoire) (valuation : Valuation Value.{u}) (term : Expr)
    (w : Nat → Value.{u}) : Value.{u} :=
  term.eval (policy.collectionOperations collection) policy.booleans (external repertoire) valuation w

end Silmaril.Logic.Temporal.TLA.DataElab.Strings
