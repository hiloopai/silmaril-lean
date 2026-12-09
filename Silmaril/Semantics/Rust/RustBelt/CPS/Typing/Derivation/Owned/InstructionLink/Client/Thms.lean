module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Client.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationInstructionLinkClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient

open Iris Iris.ProgramLogic Lifetime

theorem source : InstructionMainDerivation imports "ret" code :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient.source

theorem read_certificate {GF : BundledGFunctors} [TypeG GF] (L : LocalCtx) :
    InstructionCertificate (GF := GF) (readDecl L) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient.read_certificate L

theorem store_certificate {GF : BundledGFunctors} [TypeG GF] (L : LocalCtx) :
    InstructionCertificate (GF := GF) (storeDecl L) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient.store_certificate L

theorem certificates {GF : BundledGFunctors} [TypeG GF] (κ : Lft) :
    InstructionCertificates (GF := GF) (imports κ) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient.certificates κ

/-- The false flag triggers a self jump. The true arm executes the linked
move-read and store using the passed box, then frees it and the captured frame. -/
theorem linked_recursive_sound {reached : Config}
    (reach : Reaches ([entry (instructionMainValue source)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  instruction_main_sound (GF := typeSigma) source (fun [TypeG typeSigma] => certificates) reach

theorem linked_recursive_adequate :
    adequate .NotStuck (entry (instructionMainValue source)) Heap.empty (fun _ _ => True) :=
  instruction_main_adequate (GF := typeSigma) source (fun [TypeG typeSigma] => certificates)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkClient
