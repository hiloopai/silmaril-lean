module

public import Silmaril.Compiler.C.WordDiamond.Defs
public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Thms
import Silmaril.Proofs.Compiler.C.WordDiamond.Correctness

public section
namespace Silmaril.Compiler.C.WordDiamond

open Silmaril.Machine.Lir (Memory Word)
open Silmaril.Machine.SeaOfNodes.Diamond
open Silmaril.SSA.SeaOfNodes.Diamond
open Silmaril.Isotope.LambdaSSA.Semantics

variable {body : Body} {target : RTL.WordDiamond Producers}

/-- The scoped MLIR body returns the C value for either branch. The C activation
preserves the caller's state. -/
theorem run_eq_mlir (related : body.LowersTo target)
    (x y : Word) {σ : Type} (initial : σ) :
    body.run x y initial =
      .ok (.returned (MLIR.denote RTL.model target (RTL.entry x y)), initial) :=
  Proofs.run_eq_mlir related x y initial

/-- The machine RTL.SSA return agrees with the C return and preserves memory. -/
theorem rtl_returns_iff (related : body.LowersTo target)
    (x y result : Word) (initial final : Memory) :
    (RTL.lower target).oracle 0 [x, y] initial [result] final ↔
      body.run x y initial = .ok (.returned result, final) :=
  Proofs.rtl_returns_iff related x y result initial final

/-- The λSSA body exits at label zero with the encoded C return and preserves
the ambient state. -/
theorem lambdaSSA_eval_iff (related : body.LowersTo target)
    (x y : Word) {σ : Type} (initial final : σ) (label : Nat)
    (payload : Silmaril.Isotope.Value (LambdaSSA.Atom RTL.model)) :
    Region.Eval (LambdaSSA.instruction RTL.model) (LambdaSSA.inputEnv RTL.model (RTL.entry x y))
        (LambdaSSA.lower target) initial label payload final ↔
      ∃ result, body.run x y initial = .ok (.returned result, final) ∧
        label = 0 ∧ payload = LambdaSSA.encode RTL.model (sort := RTL.word) result :=
  Proofs.lambdaSSA_eval_iff related x y initial final label payload

end Silmaril.Compiler.C.WordDiamond
