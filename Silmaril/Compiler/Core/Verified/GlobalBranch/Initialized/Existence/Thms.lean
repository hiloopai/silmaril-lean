module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Initialized.Existence

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics Preexec
open Silmaril.Logic.Smt

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}

/-- Acceptance is proved from preparation, without a successful checker premise. -/
theorem Prepared.canonicalBounded (p : Prepared c file seed base) (thread : ThreadId) :
    p.shape.Bounded thread p.readValues p.canonical :=
  p.canonicalBoundedProof thread

/-- The executable check cannot reject a prepared capture's canonical witness. -/
theorem Prepared.canonicalCheck_succeeds (p : Prepared c file seed base) (thread : ThreadId) :
    (p.checkCanonical thread).isSome = true :=
  p.canonicalCheck_succeedsProof thread

/-- For any successfully compiled staged family, a satisfying model exists
with the canonical choices, all satisfying models give the same read pair,
and the actual initialized Raw phases have that result. -/
theorem Prepared.closes (p : Prepared c file seed base) {thread : ThreadId}
    (family : Branch.Staged.Family p.shape thread (Branch.Staged.readCases p.shape)) (labels : Labels) :
    (∃ hv : p.readValues ∈ Branch.Staged.readCases p.shape, ∃ ρ,
      (Branch.Staged.script (family p.readValues hv)).Holds ρ ∧
      FiniteGuarded.Staged.Agrees (WitnessSmt.declarations Branch.Rows) (WitnessSmt.encode p.canonical) ρ) ∧
    (∀ v (hv : v ∈ Branch.Staged.readCases p.shape) {ρ : Model},
      (Branch.Staged.script (family v hv)).Holds ρ → v = p.readValues) ∧
    p.Initializes ∧ p.ReaderReturns labels p.value :=
  p.closesProof family labels

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
