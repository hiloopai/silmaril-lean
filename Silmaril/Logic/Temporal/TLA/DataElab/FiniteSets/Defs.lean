module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! Source interpretation of the pinned FiniteSets declarations. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.FiniteSets

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

@[expose] public section

def finiteSetsId : ModuleId := "tlaplus/" ++ Sequences.revision ++ "/FiniteSets"

def isFiniteSetId : BindingId := .declared ⟨finiteSetsId, [.unit 2]⟩
def cardinalityId : BindingId := .declared ⟨finiteSetsId, [.unit 3]⟩

/-- The caller attests that all three trees came from the unedited standard
sources at `Sequences.revision`. The source check script verifies the exact fixture bytes. -/
structure Standards where
  naturals : Surface.Module
  sequences : Surface.Module
  finiteSets : Surface.Module

/-- A registry resolved with the three standards under their reserved IDs. -/
structure Checked where
  private mk ::
  registry : CheckedRegistry

abbrev Operator := Sum NumericPrimitive FiniteSetOp

def operatorAt : BindingId → Option Operator
  | id@(.declared ⟨home, [.unit unit]⟩) =>
    if home = finiteSetsId then
      match unit with
      | 2 => some (.inr .isFiniteSet)
      | 3 => some (.inr .cardinality)
      | _ => none
    else (Sequences.parsedNumericAt id).map Sum.inl
  | _ => none

def Operator.arity (op : Operator) : Nat :=
  op.elim NumericPrimitive.arity (fun _ => 1)

def signature : ExternalSignature := fun id => (operatorAt id).map Operator.arity

end

public def resolve (standards : Standards) (inputs : Registry) (root : ModuleId) :
    Except Resolution.Diagnostic Checked := do
  let registry ← resolveWith .namedFunctionInstanceSyntax
    ((Sequences.naturalsId, .parsed standards.naturals []) ::
      (Sequences.sequencesId, .parsed standards.sequences [("Naturals", Sequences.naturalsId)]) ::
      (finiteSetsId, .parsed standards.finiteSets
        [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]) :: inputs) root
  return ⟨registry⟩

private def bindPrimitive (id : BindingId) : Bool :=
  if let .declared site := id then
    -- All parsed Naturals bodies are tool stubs. Unadmitted ones produce a
    -- missing-primitive diagnostic instead of acquiring a source denotation.
    site.moduleId == Sequences.naturalsId || (operatorAt id).isSome
  else false

/-- Select a closed state expression with the ordinary collection lowering.
Only the pinned FiniteSets IDs and admitted numeric IDs have primitive
interpretations here. Other source operators expand as usual. -/
public def Checked.lowerState (checked : Checked) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature .collections) :=
  Endpoints.lowerStateIn checked.registry [] signature .collections maxDepth id
    { parsedPrimitive := bindPrimitive }

private noncomputable def run (invalid : FiniteSetPolicy.{u}) :
    FiniteSetOp → Value.{u} → Value.{u}
  | .isFiniteSet => Value.isFiniteSet invalid
  | .cardinality => Value.cardinality invalid

private noncomputable def unary (f : Value.{u} → Value.{u}) : Primitive Value.{u} 1 where
  apply
    | [v] => f v
    | _ => .set .empty
  spec args result := ∀ v, args = [v] → result = f v
  sound := by
    rintro _ _ v rfl
    rfl

private noncomputable def interpret (policy : Policy.{u}) (invalid : FiniteSetPolicy.{u})
    (arity : Nat) : (op : Option Operator) → op.map Operator.arity = some arity →
      Primitive Value.{u} arity
  | none, admitted => by simp at admitted
  | some (.inl op), admitted => (Option.some.inj admitted) ▸ policy.primitive op
  | some (.inr op), admitted => (Option.some.inj admitted) ▸ unary (run invalid op)

public noncomputable def external (policy : Policy.{u}) (invalid : FiniteSetPolicy.{u}) :
    ExternalInterpretation Value.{u} signature :=
  fun id arity => interpret policy invalid arity (operatorAt id)

end Silmaril.Logic.Temporal.TLA.DataElab.FiniteSets
