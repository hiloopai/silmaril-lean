module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.ForkClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationInstructionLinkForkClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient

open Iris Iris.ProgramLogic Lifetime

theorem source : InstructionMainDerivation imports "ret" code :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient.source

theorem certificates {GF : BundledGFunctors} [TypeG GF] (κ : Lft) :
    InstructionCertificates (GF := GF) (imports κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient.certificates κ

/-- Every configuration reached by the linked fork is race-free, and each
thread in it is non-stuck. -/
theorem linked_fork_sound {reached : Config}
    (reach : Reaches ([entry (instructionMainValue source)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  instruction_main_sound (GF := typeSigma) source (fun [TypeG typeSigma] => certificates) reach

theorem linked_fork_adequate :
    adequate .NotStuck (entry (instructionMainValue source)) Heap.empty (fun _ _ => True) :=
  instruction_main_adequate (GF := typeSigma) source (fun [TypeG typeSigma] => certificates)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient
