module

public import Silmaril.ProofFormats.TLA.Alethe.Defs
import Silmaril.Proofs.ProofFormats.TLA.Alethe

namespace Silmaril.ProofFormats.TLA.Alethe

open Silmaril.Logic.Temporal.TLA.ProofFrontEnd (Interpretation Obligation)
open Silmaril.Logic.Smt (SE)
open Silmaril.Consequence.Resolution (Holds)

universe u

/-- Refuting the encoded hypotheses and negated goal suffices for source validity. -/
public theorem valid_of_refutes {V : Type u} {obligation : Obligation} {problem : Problem}
    (encoded : encode obligation = .ok problem)
    (refutes : ¬ ∃ a : SE → Prop, ∀ φ ∈ problem.assertions, Holds a φ)
    (model : Interpretation V) : obligation.Valid model :=
  Silmaril.Proofs.ProofFormats.TLA.Alethe.valid_of_refutes encoded refutes model

/-- An accepted refutation proves the original lowered obligation in every data interpretation. -/
public theorem check_sound {V : Type u} {obligation : Obligation} {certificate : List UInt8}
    (h : check obligation certificate = .ok ()) (model : Interpretation V) :
    obligation.Valid model :=
  Silmaril.Proofs.ProofFormats.TLA.Alethe.check_sound h model

end Silmaril.ProofFormats.TLA.Alethe
