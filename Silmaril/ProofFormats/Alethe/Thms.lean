module

public import Silmaril.ProofFormats.Alethe.Defs
public import Silmaril.Logic.Consequence.Resolution.Thms
public import Silmaril.Logic.Consequence.Refutation.Defs
import Silmaril.Proofs.ProofFormats.Alethe

/-!
# Alethe refutations: soundness

`checkRefutation_sound`: when an Alethe proof of the supported fragment checks against an SMT-LIB
problem, no valuation of the atoms satisfies all of the problem's assertions (propositional
unsatisfiability). The translation of the proof is untrusted: only the clause checker is relied
on.
-/

@[expose] public section

namespace Silmaril.ProofFormats.Alethe

open Silmaril.Consequence (Line)
open Silmaril.Consequence.Resolution
open Silmaril.Logic.Smt (SE)

/-- Replay of translated lines refutes the supplied assertion trees. -/
theorem finish_refutes {assertions checked : List SE} {lines : List (Line Rule Clause)}
    (h : finish assertions lines = .ok checked) :
    ¬ ∃ v : SE → Prop, ∀ φ ∈ assertions, Holds v φ :=
  refutes_units (Proofs.ProofFormats.Alethe.finish_sound h).2

/-- Use replay as a checker for the standard unsatisfiability judgment on assertion lists. -/
theorem finish_unsat {assertions checked : List SE} {lines : List (Line Rule Clause)}
    (h : finish assertions lines = .ok checked) : Consequence.Refutation.Unsat Holds assertions :=
  fun valuation satisfies => finish_refutes h ⟨valuation, satisfies⟩

/-- An accepted proof refutes the supplied assertion trees. -/
theorem checkAssertions_sound {assertions : List SE} {proof : List UInt8}
    (h : checkAssertions assertions proof = .ok ()) :
    ¬ ∃ v : SE → Prop, ∀ φ ∈ assertions, Holds v φ :=
  Proofs.ProofFormats.Alethe.checkAssertions_sound h

/-- **An accepted Alethe refutation refutes the problem's assertions.** -/
theorem checkRefutation_sound {problem proof : List UInt8} {φs : List SE}
    (h : checkRefutation problem proof = .ok φs) : ¬ ∃ v : SE → Prop, ∀ φ ∈ φs, Holds v φ :=
  Proofs.ProofFormats.Alethe.checkRefutation_sound h

end Silmaril.ProofFormats.Alethe
