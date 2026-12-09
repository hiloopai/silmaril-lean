module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.FunctionInstructionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationFunctionInstructionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient

open Iris.ProgramLogic Lifetime

theorem instruction (root : Lft) :
    Instruction ["number", "flag", "return"] [(root, [])] []
      captures function.expr ⟨[], some (.function scheme)⟩ :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient.instruction root

theorem derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient.derived

theorem closed_adequate :
    adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

theorem closed_sound {reached : Config} (reach : Reaches ([entry (mainValue derived)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  main_sound derived reach

/-- The forked thread reaches the branch that writes the captured integer. -/
theorem child_uses_captures :
    Reaches ([entry (mainValue derived)], Heap.empty) ([afterFork, capturedBranch], Heap.empty) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient.child_uses_captures

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient
