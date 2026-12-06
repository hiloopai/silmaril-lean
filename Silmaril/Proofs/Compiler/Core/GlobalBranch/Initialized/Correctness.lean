module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Thms
import Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Logic.Smt

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}

/-- Two certified Raw phases joined by the initializer's returned pointer and
exact ending memory. This does not identify the join with upstream startup. -/
theorem Prepared.operatesProof (p : Prepared c file seed base) (labels : Labels) :
    p.Initializes ∧ p.ReaderReturns labels p.value := by
  refine ⟨⟨p.slot.trace, p.slot.returned, p.slot.events⟩, ?_⟩
  have fit : IsInt (p.arms (p.old == c.reader.compare)).arm.literal := by
    rw [(p.arms (p.old == c.reader.compare)).literal]
    cases h : (p.old == c.reader.compare)
    · exact p.admitted.2.2.2.2.2
    · exact p.admitted.2.2.2.2.1
  exact p.result.entryToReturn p.arms file labels base p.slot.initialized p.admitted.2.2.2.1 fit
    p.integerRuntime p.loadedRuntime

/-- Use a staged model's own selectors and clocks. This direction needs RF
source premises explicitly; satisfaction alone is not used to guess them. -/
theorem Prepared.agreesProof (p : Prepared c file seed base) {thread : Preexec.ThreadId} {v : Branch.ReadValues}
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
      p.Initializes ∧ p.ReaderReturns labels v.result := by
  obtain ⟨hr,rep,hw,recover⟩ := Branch.Staged.decode k ok
  obtain ⟨payload,output⟩ := p.shape.sequentialValues thread v _ hw (first hr) (last hr)
  have guard : v.guard = p.old := Option.some.inj payload |>.symm
  rw [guard] at output
  have value : v.result = p.value := by
    change v.result = (if p.old == c.reader.compare then c.reader.yes else c.reader.no).literal
    change v.result = (if p.old == c.reader.compare then c.reader.yes.literal else c.reader.no.literal) at output
    split <;> split at output <;> simp_all
  exact ⟨hr,rep,hw,recover,guard,value,value ▸ p.operatesProof labels⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
