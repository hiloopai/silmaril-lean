module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Bags.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.Sequences.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! Source interpretation of the pinned Bags declarations.

`SetToBag`, `(+)`, `(-)`, `\sqsubseteq`, `IsABag`, `CopiesIn`, `BagIn`,
`BagToSet` and `EmptyBag` lower from their own parsed bodies. Only
`BagCardinality` and `BagUnion`, whose bodies call the recursive `LOCAL Sum`,
and `SubBag`, whose body defines the recursive function `RSB`, have direct
interpretations at their resolved IDs. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Bags

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

@[expose] public section

def bagsId : ModuleId := "tlaplus/" ++ Sequences.revision ++ "/Bags"

def bagCardinalityId : BindingId := .declared ⟨bagsId, [.unit 13]⟩

/-- `BagUnion`, unit 9. Its body calls `LOCAL Sum` (unit 8). -/
def bagUnionId : BindingId := .declared ⟨bagsId, [.unit 9]⟩

/-- `SubBag`, unit 11. Its body is a `LET` with the recursive function `RSB`. -/
def subBagId : BindingId := .declared ⟨bagsId, [.unit 11]⟩

/-- The caller attests that both trees came from the unedited standard
sources at `Sequences.revision`. The source check script verifies the exact fixture bytes. -/
structure Standards where
  naturals : Surface.Module
  bags : Surface.Module

/-- The pinned `Bags.tla` ends with a plain-text change log after its closing
line. SANY leaves that text unread, while the native parser requires complete
input. Keep the lines through the first one starting with `====`, provided the
dropped text starts no other module. -/
def moduleUnit (text : String) : Option String :=
  let lines := text.splitOn "\n"
  match lines.findIdx? (·.startsWith "====") with
  | none => none
  | some last =>
    if (lines.drop (last + 1)).any (fun line => (line.splitOn "MODULE").length > 1) then none
    else some ("\n".intercalate (lines.take (last + 1)) ++ "\n")

/-- A registry resolved with both standards under their reserved IDs. -/
structure Checked where
  private mk ::
  registry : CheckedRegistry

abbrev Operator := Sum NumericPrimitive BagOp

def operatorAt : BindingId → Option Operator
  | id@(.declared ⟨home, [.unit unit]⟩) =>
    if home = bagsId then
      if unit = 13 then some (.inr .bagCardinality)
      else if unit = 9 then some (.inr .bagUnion)
      else if unit = 11 then some (.inr .subBag) else none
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
      (bagsId, .parsed standards.bags [("Naturals", Sequences.naturalsId)]) :: inputs) root
  return ⟨registry⟩

private def bindPrimitive (id : BindingId) : Bool :=
  if let .declared site := id then
    -- All parsed Naturals bodies are tool stubs. Unadmitted ones produce a
    -- missing-primitive diagnostic instead of acquiring a source denotation.
    site.moduleId == Sequences.naturalsId || (operatorAt id).isSome
  else false

/-- Select a closed state expression with the ordinary collection lowering.
Only `BagCardinality`, `BagUnion`, `SubBag` and the admitted numeric IDs have primitive
interpretations here. Other source operators, including the remaining Bags
definitions, expand from their parsed bodies. -/
public def Checked.lowerState (checked : Checked) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature .collections) :=
  Endpoints.lowerStateIn checked.registry [] signature .collections maxDepth id
    { parsedPrimitive := bindPrimitive }

private noncomputable def unary (f : Value.{u} → Value.{u}) : Primitive Value.{u} 1 where
  apply
    | [v] => f v
    | _ => .set .empty
  spec args result := ∀ v, args = [v] → result = f v
  sound := by
    rintro _ _ v rfl
    rfl

private noncomputable def interpret (policy : Policy.{u}) (invalid : BagPolicy.{u})
    (arity : Nat) : (op : Option Operator) → op.map Operator.arity = some arity →
      Primitive Value.{u} arity
  | none, admitted => by simp at admitted
  | some (.inl op), admitted => (Option.some.inj admitted) ▸ policy.primitive op
  | some (.inr .bagCardinality), admitted =>
    (Option.some.inj admitted) ▸ unary (Value.bagCardinality invalid)
  | some (.inr .bagUnion), admitted =>
    (Option.some.inj admitted) ▸ unary (Value.bagUnion invalid)
  | some (.inr .subBag), admitted =>
    (Option.some.inj admitted) ▸ unary (Value.subBag invalid)

public noncomputable def external (policy : Policy.{u}) (invalid : BagPolicy.{u}) :
    ExternalInterpretation Value.{u} signature :=
  fun id arity => interpret policy invalid arity (operatorAt id)

end Silmaril.Logic.Temporal.TLA.DataElab.Bags
