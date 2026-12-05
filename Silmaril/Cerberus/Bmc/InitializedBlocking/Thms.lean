module

public import Silmaril.Cerberus.Bmc.InitializedBlocking.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedBlocking.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedBlocking

open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads
open Silmaril.Logic.Smt

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

/-- Scalar-value recovery only changes the validity checks, not the positive
blocking footprint from these choices. -/
theorem footprint_decoded (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) :
    GenericExtraction.footprint p.metadata.preexec v (candidate (p.fixed v (observations c flags) loc) w) display =
      GenericExtraction.footprint p.metadata.preexec v ((p.decodedMetadata v (observations c flags) loc values).candidate w)
        display := rfl

/-- Under the same valuation and checked carrier/location, the assertion is
false exactly when the next assignment retains all old positive blocking
observations. No SAT hypothesis on the second assignment is needed. -/
theorem eval_clause {ρ : Model} (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (old next : WitnessSmt.Choices (ids p.metadata.preexec).length) (display : Bool)
    (h : WitnessSmt.Represents ρ next) :
    let x := p.fixed v (observations c flags) loc
    let pre := p.metadata.preexec
    let retained := Retains (GenericExtraction.footprint pre v (candidate x old) display)
      (GenericExtraction.footprint pre v (candidate x next) display)
    ∃ b, (clause c flags v loc old display).eval (ScalarRfScript.declarations (ids pre).length) ρ = some (.bool b) ∧
      (b = false ↔ retained) :=
  Proofs.Cerberus.Bmc.InitializedBlocking.eval_clause c flags v loc old next display h

/-- A recovered satisfying model is rejected by its own fixed-valuation
blocking assertion. This does not run or modify a solver. -/
theorem emitted_self (c : Projection p env t) (flags : Flags p) (v : σ) (s : Script)
    (hs : script c v flags = some s) (ρ : Model) (hm : s.Holds ρ) (display : Bool) :
    ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (term : Term),
      decodeClause c flags v ρ hr display = some term ∧
        term.eval (ScalarRfScript.declarations (ids p.metadata.preexec).length) ρ = some (.bool false) :=
  Proofs.Cerberus.Bmc.InitializedBlocking.emitted_self c flags v s hs ρ hm display

end Silmaril.Cerberus.Bmc.InitializedBlocking
