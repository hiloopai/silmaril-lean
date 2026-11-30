module

public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.Thms
public import Silmaril.SSA.SeaOfNodes.Diamond.LambdaSSA.Thms
public import Silmaril.SSA.SeaOfNodes.Diamond.MLIR.Thms
import Silmaril.Proofs.Machine.SeaOfNodes.Diamond.RTL.MLIR.Returns

/-! # Return agreement for three representations of the typed word diamond -/

public section

namespace Silmaril.Machine.SeaOfNodes.Diamond.RTL

open Silmaril.Machine.Lir (Memory Word)
open Silmaril.SSA.SeaOfNodes.Diamond
open Silmaril.Isotope.LambdaSSA.Semantics

variable {sigs : List (List PortTy)}

/-- The emitted machine RTL returns precisely the sole result of the scoped
MLIR body in the model induced by `WordOp`, preserving machine memory. -/
theorem lower_returns_iff_mlir (g : WordDiamond sigs) (x y : Word)
    (initial final : Memory) (returned : List Word) :
    (lower g).oracle 0 [x, y] initial returned final ↔
      returned = [MLIR.denote model g (entry x y)] ∧ final = initial :=
  Proofs.lower_returns_iff_mlir g x y initial final returned

/-- The scheduled λSSA region exits at label zero with the encoding of the
same scoped MLIR result and leaves its ambient state unchanged. -/
theorem lower_lambdaSSA_eval_iff_mlir (g : WordDiamond sigs) (x y : Word)
    {σ : Type} (initial final : σ) (label : Nat)
    (payload : Silmaril.Isotope.Value (LambdaSSA.Atom model)) :
    Region.Eval (LambdaSSA.instruction model) (LambdaSSA.inputEnv model (entry x y))
        (LambdaSSA.lower g) initial label payload final ↔
      label = 0 ∧ payload = LambdaSSA.encode model (MLIR.denote model g (entry x y)) ∧
        final = initial := by
  rw [MLIR.denote_eq]
  exact LambdaSSA.lower_eval_iff g model (entry x y) initial final label payload

end Silmaril.Machine.SeaOfNodes.Diamond.RTL
