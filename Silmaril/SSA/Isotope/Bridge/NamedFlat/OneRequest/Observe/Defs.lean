module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Defs

/-! # Typed weak observations of actual named RTL runs

The named RTL runner (`CFG.Cyclic.run` with `treeModel`) needs a value carrier
one universe above its events. The choice primitives `choicePrimitive pe ch`
answer over the small carrier `RAtom α Φ`.

- `choiceRun`: run the actual mutable RTL table under the choice primitive
  lifted to `ULift (RAtom α Φ)`. Requests and replies are the original
  events. Number the exit, then lower the result values.
- `choiceObs`: its typed weak observation (`RawChoice.obs`) after packing the
  numbered exit, as for flat-graph regions.

No new semantics is introduced: these are the existing RTL runner and the
existing observation, joined by `ULift`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics.Interaction (mapTree mapTransfer liftPrim Event)
open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (Choice)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- The actual mutable RTL run under a lifted choice primitive, lowered. -/
noncomputable def choiceRun (pe : ε) (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K)
    (store : V → Value (ULift.{1} (RAtom α Φ))) :
    Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (LambdaSSA.Semantics.Interaction.Transfer (RAtom α Φ)) :=
  mapTree (mapTransfer ULift.down)
    (CFG.Cyclic.run (treeModel (liftPrim ULift.up ULift.down (choicePrimitive pe ch))) graph store >>=
      fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t)))

/-- Typed weak observations of the actual RTL run, with packed exits. -/
noncomputable def choiceObs (pe : ε) (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (D : Ty α) :=
  LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs D ((choiceRun pe ch graph exits store >>= fun out => pure (packedExitValue out.1 out.2)) :
    Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))

end Silmaril.Isotope.Bridge.NamedFlat
