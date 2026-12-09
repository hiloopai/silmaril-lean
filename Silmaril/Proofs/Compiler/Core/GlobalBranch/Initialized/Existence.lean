module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Canonical.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics Preexec
open Silmaril.Logic.Smt

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}

private theorem canonicalValues_eq (p : Prepared c file seed base) : p.shape.canonicalValues = p.readValues := by
  change Branch.ReadValues.mk p.old (if p.old == c.reader.compare then c.reader.yes.literal else c.reader.no.literal) =
    Branch.ReadValues.mk p.old (if p.old == c.reader.compare then c.reader.yes else c.reader.no).literal
  cases h : (p.old == c.reader.compare) <;> rfl

/-- Acceptance is proved from preparation, without a successful checker premise. -/
theorem Prepared.canonicalBoundedProof (p : Prepared c file seed base) (thread : ThreadId) :
    p.shape.Bounded thread p.readValues p.canonical := by
  have h := p.shape.canonicalBounded thread
  rw [canonicalValues_eq p] at h
  exact h

/-- The executable check cannot reject a prepared capture's canonical witness. -/
theorem Prepared.canonicalCheck_succeedsProof (p : Prepared c file seed base) (thread : ThreadId) :
    (p.checkCanonical thread).isSome = true := by
  obtain ⟨baseOK, bs, catOK, all⟩ := p.canonicalBoundedProof thread
  unfold Prepared.checkCanonical
  simp only [dite_eq_left baseOK]
  have cached : Cat.Cached.evalChecks ((p.shape.fixed thread p.readValues).env p.canonical) Cat.RC11.program = .ok bs :=
    (Cat.Cached.evalChecks_eq ..).trans catOK
  split
  · rename_i err eq
    rw [cached] at eq
    cases eq
  · rename_i verdicts eq
    rw [cached] at eq
    cases eq
    simp [all]

/-- For any successfully compiled staged family, a satisfying model exists
with the canonical choices, all satisfying models give the same read pair,
and the actual initialized Raw phases have that result. -/
theorem Prepared.closesProof (p : Prepared c file seed base) {thread : ThreadId}
    (family : Branch.Staged.Family p.shape thread (Branch.Staged.readCases p.shape)) (labels : Labels) :
    (∃ hv : p.readValues ∈ Branch.Staged.readCases p.shape, ∃ ρ,
      (Branch.Staged.script (family p.readValues hv)).Holds ρ ∧
      FiniteGuarded.Staged.Agrees (WitnessSmt.declarations Branch.Rows) (WitnessSmt.encode p.canonical) ρ) ∧
    (∀ v (hv : v ∈ Branch.Staged.readCases p.shape) {ρ : Model},
      (Branch.Staged.script (family v hv)).Holds ρ → v = p.readValues) ∧
    p.Initializes ∧ p.ReaderReturns labels p.value := by
  refine ⟨Branch.Staged.extend family (p.canonicalBoundedProof thread), ?_, p.operates labels⟩
  intro v hv ρ sat
  obtain ⟨_,_,_,_,_,_,old,value,_⟩ := p.agrees (family v hv) sat labels
  cases v
  simp_all [Prepared.readValues]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
