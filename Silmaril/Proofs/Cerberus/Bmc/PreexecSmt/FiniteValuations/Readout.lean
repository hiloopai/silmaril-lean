module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout.Proofs

open Preexec Silmaril.Logic.Smt WitnessSmt GenericExtraction.ModelUB

variable {σ : Type} {p : Preexecution σ}

theorem extract_of_holds (m : Metadata p) (domain : List σ) (hp : m.checkPartition = true) (display : Bool)
    {ρ : Model} (hm : (script m domain).Holds ρ) :
    ∃ v ∈ domain, (m.script v).Holds ρ ∧ ∃ hr : @InRange (ids p).length ρ,
      Represents ρ (decode ρ hr) ∧
      Agrees (DecodedUB.readout (m.fixed v) ρ) ((m.candidate (decode ρ hr)).envForRC11 p v display) ∧
      (∃ r, ConcreteRC11.run p v (m.candidate (decode ρ hr)) display = .ok (.checked r) ∧ r.consistent = true) ∧
      let c := m.candidate (decode ρ hr)
      let es := edges p c display (DecodedUB.readout (m.fixed v) ρ)
      ubView (GenericExtraction.extract p v c display) = some ([("race", es)], es.isEmpty) := by
  obtain ⟨v, hv, hs⟩ := (holds_iff m domain ρ).mp hm
  obtain ⟨hr, hrep, hpass⟩ := decode_of_holds hs
  obtain ⟨hr', hub⟩ := DecodedUB.extract_of_holds m v hp display hs
  exact ⟨v, hv, hs, hr, hrep, DecodedUB.agrees m v display hrep,
    checked_of_passes m v hp _ display hpass, hub⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Readout.Proofs
