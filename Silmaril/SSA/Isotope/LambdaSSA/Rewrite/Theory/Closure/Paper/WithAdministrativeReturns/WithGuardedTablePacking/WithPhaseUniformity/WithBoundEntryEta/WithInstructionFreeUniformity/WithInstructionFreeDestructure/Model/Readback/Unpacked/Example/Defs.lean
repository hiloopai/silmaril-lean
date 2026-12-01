module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Model.Readback.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Category.Syntax.Iteration.Defs

/-! # A sum dispatcher with and without a one-label feedback CFG

The capture is one variable of type `A + B` and the ordered exits are
`[A, B]`. Both singleton regions read the payload from the packed record and
tag it with its exit position. `loop` wraps the dispatcher in a nonempty CFG
whose single block exits on its first round.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Example

open Silmaril.DeBruijn (lift)

universe u v
variable {τ : Type u} [TypeFormers τ] {Φ : Type v}

/-- Read the payload of a packed record, then case on it and return `a` or `b`. -/
def route (a b : Tm Φ) : Region Φ :=
  (Region.let₂ (.var 0) (.br 0 (.var 0))).lsubst (fun _ =>
    (Region.case (.var 0) ((Region.br 0 a).renameVars (lift Nat.succ))
      ((Region.br 0 b).renameVars (lift Nat.succ))).renameVars (lift Nat.succ))

/-- Tag the left payload with exit 0 and the right payload with exit 1. -/
def direct : Region Φ := route (.inl (.var 0)) (.inr (.inl (.var 0)))

/-- The same dispatch inside a one-label feedback CFG that leaves immediately. -/
def loop (A B : τ) : Region Φ :=
  SyntacticCategory.iterateRegion (packedInputType [Silmaril.coprod A B])
    (route (.inl (.inl (.var 0))) (.inl (.inr (.inl (.var 0)))))

/-- The two singleton regions at the original capture and ordered exits. -/
def directRegion (A B : τ) : Region Φ := unpacked [Silmaril.coprod A B] [A, B] direct
def loopRegion (A B : τ) : Region Φ := unpacked [Silmaril.coprod A B] [A, B] (loop A B)

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure.Example
