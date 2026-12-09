module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.LifetimeClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationInstructionLinkLifetimeClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient

open Iris Iris.ProgramLogic Lifetime

theorem source : InstructionMainDerivation imports "ret" code :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient.source

theorem certificates {GF : BundledGFunctors} [TypeG GF] (outer : Lft) :
    InstructionCertificates (GF := GF) (imports outer) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient.certificates outer

/-- The main writes through the fresh unique view, ends its lifetime, and
frees the recovered owner and the disjoint frame. -/
theorem linked_lifetime_sound {reached : Config}
    (reach : Reaches ([entry (instructionMainValue source)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  instruction_main_sound (GF := typeSigma) source (fun [TypeG typeSigma] => certificates) reach

theorem linked_lifetime_adequate :
    adequate .NotStuck (entry (instructionMainValue source)) Heap.empty (fun _ _ => True) :=
  instruction_main_adequate (GF := typeSigma) source (fun [TypeG typeSigma] => certificates)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient
