module

public import Silmaril.ProofFormats.Alethe.Defs
public import Silmaril.Logic.Smt.Convention.Defs
public import Silmaril.Logic.Consequence.Refutation.Defs

@[expose] public section

namespace Silmaril.ProofFormats.Alethe.Convention

open Silmaril.Consequence.Resolution
open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia

/-- Every theory model of the refutation form induces a propositional valuation
satisfying the emitted assertions. This is the direction needed to use a
propositional refutation. -/
def PreservesModels {U : Type} {A : Signature U} {background : Set (Formula A)}
    (p : Silmaril.Logic.Smt.Uflia.Convention.Problem A background) (assertions : List SE) : Prop :=
  ∀ M ∈ (room A).modelsOf (p.refutation Silmaril.Logic.Smt.Uflia.Convention.neg),
    ∃ v : SE → Prop, Silmaril.Consequence.Refutation.SatAll Holds v assertions

end Silmaril.ProofFormats.Alethe.Convention
