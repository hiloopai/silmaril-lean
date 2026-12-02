module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ComputedContinuationClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationComputedContinuationClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ComputedContinuationClient

open Iris Iris.ProgramLogic

theorem derived : InstructionMainDerivation (fun _ => {}) "ret" code :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ComputedContinuationClient.derived

theorem certificates {GF : BundledGFunctors} [TypeG GF] :
    InstructionCertificates (GF := GF) ({} : InstructionImports) := by
  intro decl member
  cases member with
  | fixed mem | instantiate _ mem _ _ | atLifetime _ mem _ => cases mem

/-- Two integer comparisons produce the flags passed to the same recursive
target. Its false arm takes the whole box and its true arm takes the fields. -/
theorem computed_continuation_sound {reached : Config}
    (reach : Reaches ([entry (instructionMainValue derived)], Heap.empty) reached) :
    NonracingThreadpool reached.1 reached.2 ∧
      ∀ thread ∈ reached.1, PrimStep.NotStuck (thread, reached.2) :=
  instruction_main_sound (GF := typeSigma) derived (fun [TypeG typeSigma] _ => certificates) reach

theorem computed_continuation_adequate :
    adequate .NotStuck (entry (instructionMainValue derived)) Heap.empty (fun _ _ => True) :=
  instruction_main_adequate (GF := typeSigma) derived (fun [TypeG typeSigma] _ => certificates)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ComputedContinuationClient
