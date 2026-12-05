module

public import Silmaril.Cerberus.Bmc.InitializedReport.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedReport.Correctness
import Silmaril.Proofs.Cerberus.Bmc.InitializedReport.Total

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedReport

open Core Preexec PreexecCat CoreVariadic InitializedPointers InitializedThreads

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

/-- A payload cell contributes exactly its present, in-range integer. -/
theorem specified_iff (t : TargetInt) (cell : Option Int) (n : Int) :
    specified t cell = some n ↔ cell = some n ∧ t.lo ≤ n ∧ n ≤ t.hi :=
  Proofs.Cerberus.Bmc.InitializedReport.specified_iff t cell n

/-- Enrichment is all-or-nothing on the existing visible rows. For each of
those rows `detailAt` checks the operand class and, for a memory row, the
matching present signed-int cell. Inactive and initial rows need no cells. -/
theorem rows_iff (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) :
    (rows c flags v loc w values display).isSome = true ↔
      ∀ entry ∈ visible c flags v loc w values display, (detailAt c values entry.2.form entry.1).isSome = true :=
  Proofs.Cerberus.Bmc.InitializedReport.rows_iff c flags v loc w values display

/-- No reordering, inserted rows, or silent dropping of visible rows. -/
theorem erase_rows (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool)
    (enriched : List InitializedReport.Row) (h : rows c flags v loc w values display = some enriched) :
    enriched.map InitializedReport.Row.erase = GenericExtraction.projectedActions p.metadata.preexec v
      ((p.decodedMetadata v (observations c flags) loc values).candidate w) display :=
  Proofs.Cerberus.Bmc.InitializedReport.erase_rows c flags v loc w values display enriched h

theorem init_hidden (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool) (row : GenericExtraction.ActionView) :
    (p.init, row) ∉ visible c flags v loc w values display :=
  Proofs.Cerberus.Bmc.InitializedReport.init_hidden c flags v loc w values display row

/-- Exact success condition on decoded model cells, at the checked location
matrix. A SAT/model recovery proof supplies `hl` and `hr`, not a default for
any absent cell. -/
theorem decodeRows_iff (c : Projection p env t) (flags : Flags p) (v : σ) (ρ : Silmaril.Logic.Smt.Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (display : Bool)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (hl : p.location (observations c flags) = some loc) :
    let w := WitnessSmt.decode ρ hr
    let values := ScalarRfScript.decodeValues _ ρ
    (decodeRows c flags v ρ hr display).isSome = true ↔
      ∀ entry ∈ visible c flags v loc w values display, (detailAt c values entry.2.form entry.1).isSome = true := by
  simpa [decodeRows, hl, Bind.bind, Option.bind] using
    rows_iff c flags v loc (WitnessSmt.decode ρ hr) (ScalarRfScript.decodeValues _ ρ) display

/-- Erasing decoded details gives the same visible rows consumed by the
existing generic extractor, including their order. -/
theorem erase_decodeRows (c : Projection p env t) (flags : Flags p) (v : σ) (ρ : Silmaril.Logic.Smt.Model)
    (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ) (display : Bool)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (hl : p.location (observations c flags) = some loc)
    (enriched : List InitializedReport.Row) (h : decodeRows c flags v ρ hr display = some enriched) :
    let w := WitnessSmt.decode ρ hr
    let values := ScalarRfScript.decodeValues _ ρ
    enriched.map InitializedReport.Row.erase = GenericExtraction.projectedActions p.metadata.preexec v
      ((p.decodedMetadata v (observations c flags) loc values).candidate w) display :=
  erase_rows c flags v loc _ _ display enriched (by simpa [decodeRows, hl, Bind.bind, Option.bind] using h)

/-- On the checked initialized lane, bounded satisfaction gives every
visible load an in-range read cell and every visible ordinary store an
in-range copy cell. Fences need no payload. -/
theorem rows_total (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool)
    (h : p.Bounded v (observations c flags) loc w values) :
    (rows c flags v loc w values display).isSome = true :=
  Proofs.Cerberus.Bmc.InitializedReport.rows_total c flags v loc w values display h

open Silmaril.Logic.Smt in
/-- An emitted-script model gives the existing generic execution view and
matching typed action rows from the same decoded choices and scalar cells.
No extra model assertion, range premise, or report filter is required. -/
theorem extract_decoded (c : Projection p env t) (flags : Flags p) (v : σ) (s : Script)
    (hs : script c v flags = some s) (ρ : Model) (hm : s.Holds ρ) (display : Bool) :
    ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ)
        (view : GenericExtraction.ExecutionView) (enriched : List InitializedReport.Row),
        let w := WitnessSmt.decode ρ hr
        let values := ScalarRfScript.decodeValues _ ρ
        WitnessSmt.Represents ρ w ∧ p.Bounded v (observations c flags) loc w values ∧
          GenericExtraction.extract p.metadata.preexec v
            ((p.decodedMetadata v (observations c flags) loc values).candidate w) display = .ok (.execution view) ∧
          decodeRows c flags v ρ hr display = some enriched ∧ enriched.map InitializedReport.Row.erase = view.preexec.actions :=
  Proofs.Cerberus.Bmc.InitializedReport.extract_decoded c flags v s hs ρ hm display

end Silmaril.Cerberus.Bmc.InitializedReport
