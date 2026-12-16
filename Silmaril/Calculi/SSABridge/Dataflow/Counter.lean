module

public import Silmaril.Calculi.SSABridge.Dataflow.Equations
public import Silmaril.SSA.Isotope.LetParIter.While.Examples.Separation.Thms

/-! # Two requests on the same counter distinguish a fork from a sequential pair -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Dataflow.Counter

open Isotope LetIter.ProofRelevant.Semantics
open LetParIter.While.Counter (M pairing)

/-- Use the existing lawful pairing that runs both branches at the input
counter and adds their individual changes to the input. -/
@[reducible] def types : TypeModel (Ty Unit) :=
  @LambdaSSA.Semantics.Interaction.Typed.typeModel Unit ⟨fun _ => Int⟩

attribute [local instance] types

/-- Each request returns the current counter and increments it.
The pure binary operation observes the second result. -/
@[reducible] def instructions : InstructionModel (Op (sig Unit Unit)) (Ty Unit) Bool M where
  denote
    | .pure _ => fun p => pure p.2
    | .imp (.read _) => fun _ s => pure (s, s + 1)
    | .imp .start => fun _ => pure (0 : Int)
    | .imp .select | .imp .step => fun x => pure (.inl x)
  denotePure
    | .pure _, _ => fun p => p.2
    | .imp _, h => nomatch h
  denote_pure
    | .pure _, _, _ => rfl
    | .imp _, h, _ => nomatch h

def tick : Plan Unit Unit := .request () (.input false)

def concurrent := Program.expr (Plan.fork () tick tick)
def serial := Program.expr (Plan.node () tick tick)

noncomputable def run (x : Program Unit Unit Γ) : Part (Int × Int) :=
  letI := instructions
  (LetParIter.denote (ε := Bool) pairing x.typing PUnit.unit ((PUnit.unit, (0 : Int)), (0 : Int))).run 0

end Silmaril.Calculi.SSABridge.Dataflow.Counter
