module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Defs
public import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs
import Silmaril.Proofs.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout

/-! Same-model race readout for the finite-valuation union script.

The union script declares only the RF-selector and clock integers of
`WitnessSmt.declarations`. It has **no valuation cells and no race cells**: a
model satisfies it iff some listed valuation's complete ordinary script holds
(`FiniteValuations.holds_iff`). The valuation below is therefore chosen
existentially, not decoded from the model, and one model may satisfy several
listed valuations with different race reports. For the chosen valuation,
the guard readout is the literal activity of that valuation, and the race readout
evaluates that valuation's compiled `race` terms in the same model. -/

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout

open Preexec Silmaril.Logic.Smt WitnessSmt GenericExtraction.ModelUB

variable {σ : Type} {p : Preexecution σ}

/-- Some listed valuation `v` has its whole ordinary script satisfied by `ρ`. The
selector/clock cells of `ρ` decode to a witness with a consistent checked report at
`v`; the guard/race readout of `ρ` for `v` agrees with the checker environment; and
the extracted UB view is the masked race projection of that readout. UB is not a
rejection. The theorem does not make `v`, or the projection, a function of `ρ`. -/
theorem extract_of_holds (m : Metadata p) (domain : List σ) (hp : m.checkPartition = true) (display : Bool)
    {ρ : Model} (hm : (script m domain).Holds ρ) :
    ∃ v ∈ domain, (m.script v).Holds ρ ∧ ∃ hr : @InRange (ids p).length ρ,
      Represents ρ (decode ρ hr) ∧
      Agrees (DecodedUB.readout (m.fixed v) ρ) ((m.candidate (decode ρ hr)).envForRC11 p v display) ∧
      (∃ r, ConcreteRC11.run p v (m.candidate (decode ρ hr)) display = .ok (.checked r) ∧ r.consistent = true) ∧
      let c := m.candidate (decode ρ hr)
      let es := edges p c display (DecodedUB.readout (m.fixed v) ρ)
      ubView (GenericExtraction.extract p v c display) = some ([("race", es)], es.isEmpty) :=
  Proofs.extract_of_holds m domain hp display hm

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout
