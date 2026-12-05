module

public import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Defs
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Proofs.Cerberus.Bmc.DirectScalarCandidate.Coverage

@[expose] public section

namespace Silmaril.Cerberus.Bmc.DirectScalarCandidate

open Silmaril.Cerberus.Core
open CoreVariadic Preexec PreexecCat ScalarRfSmt

variable {σ : Type} {M : MemoryModel} {a : Type} {keys : CoreDirectData.InputKeys} {e : E M a}

theorem compile_rejects_iff : compile σ keys e = none ↔ generateDirect (σ := σ) keys e = none := by
  simp only [compile]
  split <;> simp_all

/-- Every store vertex, even if inactive or not ordered after its load by
ordinary `po`, has an actual source RHS and a pair in the raw copy table. -/
theorem Profile.store_coverage (p : Profile σ keys e) (r : Vertex p.metadata.preexec)
    (hk : (p.metadata.entry r).form.kind = .store) :
    ∃ l, (l, r) ∈ p.table.pairs ∧ ∃ o ∈ occurrences [] e,
      CoreActionMetadata.Classifies (pathId o.1) o.2 (p.metadata.entry r) ∧
      ∃ src ∈ occurrences [] e,
        StoreMotif keys src o (actionId p.metadata.preexec l, actionId p.metadata.preexec r) :=
  Proofs.Cerberus.Bmc.DirectScalarCandidate.store_coverage p.generated p.checked r hk

/-- An active generated store takes its specified payload from its motif
load, regardless of which store the RF selector chose for that load. -/
theorem Profile.active_store_copy (p : Profile σ keys e) (v : σ) (obs : Inputs p)
    (values : ScalarValues (ids p.metadata.preexec).length) (r : Vertex p.metadata.preexec)
    (hk : (p.metadata.entry r).form.kind = .store) (ha : (p.fixed v obs).active r = true)
    (hc : values.Copies (p.fixed v obs).active p.table.pairs) :
    ∃ l, (l, r) ∈ p.table.pairs ∧ (p.fixed v obs).active l = true ∧
      ∃ z, values.readResult l = some z ∧ values.storePayload r = some z := by
  obtain ⟨l, hl, _⟩ := p.store_coverage r hk
  exact ⟨l, hl, hc (l, r) hl ha⟩

/-- Typed bounded satisfiability on the actual generated carrier. No
additional constant-store obligations are needed: the strict profile has
none, and the raw copy obligations cover all of its stores. -/
theorem Profile.sat_iff (p : Profile σ keys e) (v : σ) (obs : Inputs p) : (p.script v obs).Sat ↔
    ∃ (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
      (values : ScalarValues (ids p.metadata.preexec).length),
      WitnessSmt.Passes (decodedFixed obs.sites (p.fixed v obs) values) w ∧
        values.Copies (p.fixed v obs).active p.table.pairs :=
  ScalarRfScript.sat_iff p.table v obs.sites (p.fixed v obs) rfl

theorem Profile.wellFormed (p : Profile σ keys e) (v : σ) (obs : Inputs p) :
    (p.script v obs).wellFormed = true := ScalarRfScript.script_wellFormed p.table obs.sites (p.fixed v obs)

theorem Profile.wellSorted (p : Profile σ keys e) (v : σ) (obs : Inputs p) :
    (p.script v obs).wellSorted = true := ScalarRfScript.script_wellSorted p.table obs.sites (p.fixed v obs)

end Silmaril.Cerberus.Bmc.DirectScalarCandidate
