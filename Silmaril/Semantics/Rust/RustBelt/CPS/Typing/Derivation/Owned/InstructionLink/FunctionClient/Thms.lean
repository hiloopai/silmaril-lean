module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.FunctionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationInstructionLinkFunctionClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient

open Iris Iris.ProgramLogic

theorem source : InstructionMainDerivation (fun _ => imports) "ret" code :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient.source

theorem certificates {GF : BundledGFunctors} [TypeG GF] : InstructionCertificates (GF := GF) imports :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient.certificates

/-- The ordinary call passes a boxed unique view to the linked function.
The function stores its captured integer and returns the same view. The
caller ends the loan and frees the owner and its disjoint frame. -/
theorem linked_function_sound {reached : Config}
    (reach : Reaches ([entry (instructionMainValue source)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  instruction_main_sound (GF := typeSigma) source (fun [TypeG typeSigma] _ => certificates) reach

theorem linked_function_adequate :
    adequate .NotStuck (entry (instructionMainValue source)) Heap.empty (fun _ _ => True) :=
  instruction_main_adequate (GF := typeSigma) source (fun [TypeG typeSigma] _ => certificates)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkFunctionClient
