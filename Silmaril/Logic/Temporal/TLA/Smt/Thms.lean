module

public import Silmaril.Logic.Temporal.TLA.Smt.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs
public import Silmaril.Logic.Reduction.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.Smt

namespace Silmaril.Logic.Temporal.TLA.Smt

open ProofFrontEnd (Interpretation Obligation)
open Silmaril.Consequence.Refutation (Unsat)
open Silmaril.Consequence.Resolution (Holds)

universe u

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
