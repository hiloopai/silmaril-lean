module

public import Silmaril.Dwarf.Frame.Program.Defs
import Silmaril.Proofs.Dwarf.Frame.Program

/-! # Table coverage, prefix semantics and validation at an instruction -/

public section

namespace Silmaril.Dwarf.Frame

theorem Fde.compile_partitions (f : Fde) (rs : List Row) (h : f.compile = .ok rs) :
    Partitions f.cie f.start f.stop rs :=
  (Silmaril.Proofs.Dwarf.Frame.compile_correct f rs h).1

/-- Every in-range PC selects one row with exactly the rules from §6.4.3
prefix interpretation, including at row boundaries. -/
theorem Fde.compile_lookup (f : Fde) (rs : List Row) (h : f.compile = .ok rs)
    (q : Nat) (lo : f.start ≤ q) (hi : q < f.stop) :
    ∃ row, lookup rs q = .ok row ∧
      (f.cie.initialize.bind fun init =>
        prefixRules f.cie init q f.start ⟨init, []⟩ f.program) = .ok row.rules :=
  (Silmaril.Proofs.Dwarf.Frame.compile_correct f rs h).2 q lo hi

theorem Partitions.lookup_outside {cie : Cie} {a b pc : Nat} {rs : List Row}
    (h : Partitions cie a b rs) (out : pc < a ∨ b ≤ pc) :
    lookup rs pc = .error .uncovered := by
  simp [lookup, Silmaril.Proofs.Dwarf.Frame.outside h out]

/-- Successful validation requires unique coverage and the matching target width. -/
theorem validateAt_iff (rs : List Row) (pc : Nat) (m : Machine) (snap : Snapshot)
    (eval : Evaluator) :
    validateAt rs pc m snap eval = .ok () ↔ AgreesAt rs pc m snap eval :=
  Silmaril.Proofs.Dwarf.Frame.at_ok rs pc m snap eval

/-- No vacuous success. Every supplied observation must independently agree. -/
theorem validateSamples_iff (rs : List Row) (xs : List Sample) (eval : Evaluator) :
    validateSamples rs xs eval = .ok () ↔
      xs ≠ [] ∧ ∀ x ∈ xs, AgreesAt rs x.pc x.machine x.caller eval :=
  Silmaril.Proofs.Dwarf.Frame.samples_ok rs xs eval

/-- Equivalence to a property of the original program and independent observations,
including both PC bounds, without mentioning the table on the specification side. -/
theorem Fde.validateAt_iff (f : Fde) (rs : List Row) (h : f.compile = .ok rs)
    (pc : Nat) (m : Machine) (snap : Snapshot) (eval : Evaluator) :
    validateAt rs pc m snap eval = .ok () ↔ f.CorrectAt pc m snap eval :=
  Silmaril.Proofs.Dwarf.Frame.correct_at f rs h pc m snap eval

end Silmaril.Dwarf.Frame
