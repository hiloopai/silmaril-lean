module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.TLC.Thms
public import Silmaril.Logic.Temporal.TLA.DataElab.FiniteSets.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Defs
import all Silmaril.Logic.Temporal.TLA.DataElab.Endpoints.Defs

/-! Source interpretation of the mathematical `:>` and `@@` from the pinned TLC module.

Both operators expand from their own parsed bodies, so no TLC declaration has a
direct interpretation. Every other TLC declaration is withheld: selecting it
reports a missing primitive instead of reading its placeholder body, so
printing, assertions, `TLCGet`/`TLCSet`, random choice and the remaining
helpers acquire no denotation here. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.TLC

open Resolution Data.Tagged
open DataElab.Tagged (NumericPrimitive Policy)

universe u

@[expose] public section

def tlcId : ModuleId := "tlaplus/" ++ Sequences.revision ++ "/TLC"

/-- Unit indices of `d :> e` and `f @@ g` in the pinned TLC module. -/
def singletonUnit : Nat := 9
def overlayUnit : Nat := 10

/-- The caller attests that all four trees came from the unedited standard
sources at `Sequences.revision`. The source check script verifies the exact fixture bytes. -/
structure Standards where
  naturals : Surface.Module
  sequences : Surface.Module
  finiteSets : Surface.Module
  tlc : Surface.Module

/-- A registry resolved with the four standards under their reserved IDs. -/
structure Checked where
  private mk ::
  registry : CheckedRegistry

/-- Only the pinned Naturals stubs have primitive interpretations. -/
def signature : ExternalSignature := fun id => (Sequences.parsedNumericAt id).map NumericPrimitive.arity

end

public def resolve (standards : Standards) (inputs : Registry) (root : ModuleId) :
    Except Resolution.Diagnostic Checked := do
  let registry ← resolveWith .namedFunctionInstanceSyntax
    ((Sequences.naturalsId, .parsed standards.naturals []) ::
      (Sequences.sequencesId, .parsed standards.sequences [("Naturals", Sequences.naturalsId)]) ::
      (FiniteSets.finiteSetsId, .parsed standards.finiteSets
        [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId)]) ::
      (tlcId, .parsed standards.tlc
        [("Naturals", Sequences.naturalsId), ("Sequences", Sequences.sequencesId),
         ("FiniteSets", FiniteSets.finiteSetsId)]) :: inputs) root
  return ⟨registry⟩

/-- The resolved declarations that expand from their pinned bodies. -/
public def admitted (id : BindingId) : Bool :=
  id == .declared ⟨tlcId, [.unit singletonUnit]⟩ || id == .declared ⟨tlcId, [.unit overlayUnit]⟩

private def bindPrimitive (id : BindingId) : Bool :=
  if let .declared site := id then
    -- Parsed Naturals bodies are tool stubs, and the TLC module's other
    -- declarations are tool helpers or outside this slice. Neither expands.
    site.moduleId == Sequences.naturalsId || (site.moduleId == tlcId && !admitted id)
  else false

/-- Select a closed state expression with the ordinary collection lowering.
`:>` and `@@` expand from their pinned bodies; other TLC declarations and the
unadmitted Naturals stubs fail with a missing primitive. -/
public def Checked.lowerState (checked : Checked) (maxDepth : Nat) (id : BindingId) :
    Except Endpoints.Diagnostic (CheckedExpr signature .collections) :=
  Endpoints.lowerStateIn checked.registry [] signature .collections maxDepth id
    { parsedPrimitive := bindPrimitive }

private noncomputable def interpret (policy : Policy.{u}) (arity : Nat) :
    (op : Option NumericPrimitive) → op.map NumericPrimitive.arity = some arity →
      Primitive Value.{u} arity
  | none, admitted => by simp at admitted
  | some op, admitted => (Option.some.inj admitted) ▸ policy.primitive op

public noncomputable def external (policy : Policy.{u}) :
    ExternalInterpretation Value.{u} signature :=
  fun id arity => interpret policy arity (Sequences.parsedNumericAt id)

end Silmaril.Logic.Temporal.TLA.DataElab.TLC
