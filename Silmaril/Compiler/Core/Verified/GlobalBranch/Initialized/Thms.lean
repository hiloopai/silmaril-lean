module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Thms
public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Initialized.Correctness

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Logic.Smt

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}

/-- Two certified Raw phases joined by the initializer's returned pointer and
exact ending memory. This does not identify the join with upstream startup. -/
theorem Prepared.operates (p : Prepared c file seed base) (labels : Labels) :
    p.Initializes ∧ p.ReaderReturns labels p.value :=
  p.operatesProof labels

/-- Use a staged model's own selectors and clocks. This direction needs RF
source premises explicitly; satisfaction alone is not used to guess them. -/
theorem Prepared.agrees (p : Prepared c file seed base) {thread : Preexec.ThreadId} {v : Branch.ReadValues}
    (k : Branch.Staged.Case p.shape thread v) {ρ : Model} (ok : (Branch.Staged.script k).Holds ρ)
    (first : ∀ hr : WitnessSmt.InRange (n := Branch.Rows) ρ,
      (WitnessSmt.decode ρ hr).rf Branch.ReadSite.guard.index = 1)
    (last : ∀ hr : WitnessSmt.InRange (n := Branch.Rows) ρ,
      (WitnessSmt.decode ρ hr).rf Branch.ReadSite.result.index = if p.shape.body.taken v then 3 else 4)
    (labels : Labels) :
    ∃ hr : WitnessSmt.InRange (n := Branch.Rows) ρ,
      let w := WitnessSmt.decode ρ hr
      WitnessSmt.Represents ρ w ∧ p.shape.Bounded thread v w ∧ p.shape.recover w = some v ∧
      v.guard = p.old ∧ v.result = p.value ∧
      p.Initializes ∧ p.ReaderReturns labels v.result :=
  p.agreesProof k ok first last labels

/-- A successful canonical check is evidence of ordinary pinned RC11
acceptance for these exact selectors and clocks. -/
theorem CanonicalCheck.bounded {p : Prepared c file seed base} {thread : Preexec.ThreadId}
    (checked : CanonicalCheck p thread) : p.shape.Bounded thread p.readValues p.canonical :=
  ⟨checked.baseOK, checked.verdicts, (Cat.Cached.evalChecks_eq ..).symm.trans checked.catOK, checked.accepted⟩

/-- Certified base checks and pinned CAT acceptance imply a satisfying staged
model whose selectors and clocks encode this exact witness. -/
theorem CanonicalCheck.extend {p : Prepared c file seed base} {thread : Preexec.ThreadId}
    (checked : CanonicalCheck p thread)
    (family : Branch.Staged.Family p.shape thread (Branch.Staged.readCases p.shape)) :
    ∃ hv : p.readValues ∈ Branch.Staged.readCases p.shape, ∃ τ,
      (Branch.Staged.script (family p.readValues hv)).Holds τ ∧
      FiniteGuarded.Staged.Agrees (WitnessSmt.declarations Branch.Rows) (WitnessSmt.encode p.canonical) τ :=
  Branch.Staged.extend family checked.bounded

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
