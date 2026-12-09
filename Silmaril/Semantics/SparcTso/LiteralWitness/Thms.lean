module

public import Silmaril.Semantics.SparcTso.LiteralWitness.Defs
public import Silmaril.Semantics.SparcTso.Execution.Defs
import Silmaril.Proofs.Semantics.SparcTso.Phased.Witness

/-!
# SPARC TSO §3.6: the literal reading violates the termination axiom

Kavanagh–Brookes (arXiv:1711.00931v4) §3.6 asserts that `π₂(E)` satisfies the
termination axiom for every `E ∈ P_E(σ)`. This fails under the literal coinductive
reading (`TsoPhasedFrom`). Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Phased.Witness`.

* `α` and `β` are chains of non-empty executable TSO phases with matching
  endpoints (`chain_α`, `chain_β`). Each phase is an execution of its pomset, and
  every phase starts where the previous one ends.
* `α · β`, of order type `ω·2`, is in the literal `P_E(σ₀)` (`literal`).
* `π₂(α · β)` violates the termination axiom (`not_termination`). The write
  `x := 1` of `β₀` lies above every read `x = 0` of `α`, so no read in that infinite
  increasing sequence is above the write.

This violation is separate from the failure of the finite-height assertion
(`Phased.not_finiteHeight_omegaTwo`). That counterexample allowed arbitrary
phases after `α`; here both halves are genuine infinite TSO executions. Under the
sequence reading the axiom holds (`tso_terminationAxiom`).
-/

public section

namespace Silmaril.Semantics.SparcTso.LiteralWitness

open Phased

/-- Every phase of `α` is an execution `(σ₀, σ₀)` of `{x = 0}`. -/
theorem exec_read (v : ℕ) : (st v, st v) ∈ Exec (readP v) :=
  Proofs.Semantics.SparcTso.Phased.Witness.exec_read v

/-- `(σ₀, σ₁)` is an execution of `x̄ := 1 → x := 1`. -/
theorem exec_write : (st 0, st 1) ∈ Exec writeP :=
  Proofs.Semantics.SparcTso.Phased.Witness.exec_write

theorem chain_α : Chain Exec BState.upd (st 0) α :=
  Proofs.Semantics.SparcTso.Phased.Witness.chain_α

theorem chain_β : Chain Exec BState.upd (st 0) β :=
  Proofs.Semantics.SparcTso.Phased.Witness.chain_β

/-- `α · β` is in the literal `P_E(σ₀)`. -/
theorem literal : TsoPhasedFrom (st 0) (omegaTwo α β) :=
  Proofs.Semantics.SparcTso.Phased.Witness.literal

/-- `π₂(α · β)` violates the termination axiom. -/
theorem not_termination : ¬ TerminationAxiom (proj (omegaTwo α β)) :=
  Proofs.Semantics.SparcTso.Phased.Witness.not_termination

end Silmaril.Semantics.SparcTso.LiteralWitness
