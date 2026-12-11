module

public import Silmaril.Calculi.ForspCBPV.Defs
import Silmaril.Proofs.Calculi.ForspCBPV.Reference

/-! Instantiate the embedding in the shared reference machine. -/

@[expose] public section
namespace Silmaril.Calculi.ForspCBPV

open Forsp.Reference (Prim World)

theorem arithmetic_correct {op a b c} (h : arithmetic op a b = some c) :
    op ≠ "quote" ∧ op ≠ "force" ∧ op.toList.head? ≠ some '#' ∧
    ∃ p, Forsp.lookup op Forsp.Reference.env = some (.prim p) ∧ ∀ e s w,
      Forsp.graph Forsp.Reference.handler p ⟨e, .data b :: .data a :: s, w⟩
        (.next, ⟨e, .data c :: s, w⟩) :=
  Proofs.arithmetic_correct h

/-- No change to the shared handler, its initial bindings or allocation. -/
def reference : Model Int64 Prim World where
  ops := arithmetic
  alloc := Forsp.Reference.rules.alloc
  rel := Forsp.graph Forsp.Reference.handler
  base := Forsp.Reference.env
  pushOp := .push
  popOp := .pop
  findPush := rfl
  findPop := rfl
  push s w h := by simp [Forsp.graph, Forsp.Reference.handler, Forsp.pushName, h]
  pop _ _ _ _ _ := rfl
  binary := arithmetic_correct

/-- Start directly on the generated object. There is no reader pass. -/
def run (fuel : Nat) (code : Forsp.Reference.Value) :
    Forsp.ListResult String Int64 Prim World :=
  Forsp.run Forsp.Reference.rules Forsp.Reference.handler fuel
    (.start code Forsp.Reference.env [] {})

end Silmaril.Calculi.ForspCBPV
