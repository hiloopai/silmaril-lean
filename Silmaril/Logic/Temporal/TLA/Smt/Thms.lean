module

public import Silmaril.Logic.Temporal.TLA.Smt.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
public import Silmaril.Logic.Reduction.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.Smt

namespace Silmaril.Logic.Temporal.TLA.Smt

open ProofFrontEnd (Interpretation Obligation Proposition)
open Silmaril.Consequence.Refutation (Unsat)
open Silmaril.Consequence.Resolution (Holds)
open Silmaril.Logic.Smt (SE)

universe u

/-- A backend that preserves the meaning of equality also preserves the reified formulas. -/
public theorem holds_encodeWith {V : Type u} (model : Interpretation V) (v : DataElab.Valuation V)
    {atom : Scalar → Scalar → Option SE} {denote : SE → Prop}
    (atomHolds : ∀ {l r φ}, atom l r = some φ → (Holds denote φ ↔ l.eval model v = r.eval model v))
    (p : Proposition) (f : Formula p.term) {φ : SE} (h : f.encodeWith atom = some φ) :
    p.holds model v ↔ Holds denote φ :=
  Silmaril.Proofs.Logic.Temporal.TLA.Smt.holds_encodeWith model v atomHolds p f h

/-- Refuting the encoded hypotheses and negated goal suffices for source validity. -/
public theorem valid_of_refutes {V : Type u} {obligation : Obligation} {problem : Problem}
    (encoded : encode obligation = .ok problem) (refutes : Unsat Holds problem.assertions)
    (model : Interpretation V) : obligation.Valid model :=
  Silmaril.Proofs.Logic.Temporal.TLA.Smt.valid_of_refutes encoded refutes model

/-- Each admitted source obligation emits one propositional refutation problem. -/
@[expose] public def reduction {V : Type u} (model : Interpretation V) :
    SoundReduction (fun input : Admitted => input.obligation.Valid model) (Unsat Holds) :=
  SoundReduction.ofList (fun input => [input.problem.assertions]) fun input proved =>
    valid_of_refutes input.encoded (proved _ (List.mem_singleton_self _)) model

end Silmaril.Logic.Temporal.TLA.Smt
