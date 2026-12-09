module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
import Silmaril.Proofs.Cerberus.Bmc.PreexecSmt.Correctness

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt

open Cat ConcreteRC11 Preexec PreexecCat WitnessSmt

variable {σ : Type} {p : Preexecution σ}

/-- The environments differ only in the field used for diagnostic visibility. -/
theorem env_eq (m : Metadata p) (v : σ) (w : Choices (ids p).length) (display : Bool) :
    (m.fixed v).env w = { (m.candidate w).envForRC11 p v display with visible := fun _ => false } :=
  Proofs.env_eq m v w display

/-- Ordinary checks agree, including their order and result values, for either display setting. -/
theorem evalChecks_eq (m : Metadata p) (v : σ) (w : Choices (ids p).length) (display : Bool) :
    RC11.program.evalChecks ((m.fixed v).env w) =
      RC11.program.evalChecks ((m.candidate w).envForRC11 p v display) :=
  Proofs.evalChecks_eq m v w display

/-- The partition check identifies the fixed initial tags with the Preexec
initial inventory used by the base checker. -/
theorem baseCheck_eq (m : Metadata p) (v : σ) (hp : m.checkPartition = true)
    (w : Choices (ids p).length) :
    ((m.fixed v).witness w).check (m.fixed v).active (m.fixed v).initial =
      BaseWitness.checkPreexec p v (m.candidate w).witness :=
  Proofs.base_eq m v hp w

/-- The pinned AST resolves all bindings, checks, and diagnostic names on every
finite environment. A report may still contain failed checks or UB. -/
theorem pinned_run_total {n : Nat} (η : Env n) : ∃ r, RC11.program.run η = .ok r :=
  Proofs.pinned_run_total η

/-- Under the metadata partition check, fixed choices pass the witness and
ordinary CAT clauses iff the bounded checker gives a consistent checked report. -/
theorem passes_iff (m : Metadata p) (v : σ) (hp : m.checkPartition = true)
    (w : Choices (ids p).length) (display : Bool) :
    Passes (m.fixed v) w ↔ ∃ r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧
      r.consistent = true := Proofs.passes_iff m v hp w display

/-- Under the metadata partition check, a satisfying model exists iff some
choices give a consistent concrete pinned RC11 report. UB is not a rejection. -/
theorem script_sat_iff (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool) :
    (m.script v).Sat ↔ ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧
      r.consistent = true := Proofs.sat_iff m v hp display

/-- Passing choices give a checked consistent report for those same choices. -/
theorem checked_of_passes (m : Metadata p) (v : σ) (hp : m.checkPartition = true)
    (w : Choices (ids p).length) (display : Bool) (h : Passes (m.fixed v) w) :
    ∃ r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧ r.consistent = true :=
  (Proofs.passes_iff m v hp w display).mp h

/-- The generic extractor accepts an already checked semantic witness on
matched metadata; UB observations need not be empty. -/
theorem extract_of_passes (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    (w : Choices (ids p).length) (h : Passes (m.fixed v) w) :
    ∃ view, GenericExtraction.extract p v (m.candidate w) display = .ok (.execution view) :=
  Proofs.extract_of_passes m v hp display w h

/-- Decode a satisfying model and use the resulting candidate with the existing
Lean extraction function, without requiring its report to be race-free. -/
theorem extract_decoded (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    {ρ : Silmaril.Logic.Smt.Model} (hm : (m.script v).Holds ρ) :
    ∃ (hr : @WitnessSmt.InRange (ids p).length ρ) (view : GenericExtraction.ExecutionView),
      Represents ρ (decode ρ hr) ∧
      GenericExtraction.extract p v (m.candidate (decode ρ hr)) display = .ok (.execution view) :=
  Proofs.extract_decoded m v hp display hm

end Silmaril.Cerberus.Bmc.PreexecSmt
