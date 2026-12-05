module

public import Silmaril.Cerberus.Bmc.ScalarRfSmt.Defs
import Silmaril.Proofs.Cerberus.Bmc.ScalarRfSmt.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScalarRfSmt

open CoreVariadic CoreCopySmt WitnessSmt Preexec PreexecCat
open Silmaril.Logic.Smt

/-- Each assertion uses the existing selector name, with the same finite
index as the RF/clock checker. Unselected and inactive reads impose no
value constraint. -/
theorem eval_selected {n : Nat} (sites : Sites n) (x : Fixed n) {terms : Inputs n}
    {Γ : List (String × Ty)} {ρ : Model} {w : Choices n} {values : ScalarValues n}
    (hd : ∀ d ∈ declarations n, d ∈ Γ) (hw : Represents ρ w) (h : terms.Agrees Γ ρ x.active values)
    (r s : Fin n) : (selectedTerm sites x terms r s).eval Γ ρ =
      some (.bool (if (x.kind r).isRead && x.active r && (w.rf r == s) then
        eligible sites x r s && (x.active s && pairValue sites values r s) else true)) :=
  Proofs.Cerberus.Bmc.ScalarRfSmt.eval_selected sites x hd hw h r s

/-- The RF value block implements the existing pointwise read check with
finite values decoded from the same terms. The selected source must be
eligible even if it is not the motif's store. -/
theorem rf_holds_iff {n : Nat} (sites : Sites n) (x : Fixed n) {terms : Inputs n}
    {Γ : List (String × Ty)} {ρ : Model} {w : Choices n} {values : ScalarValues n}
    (hd : ∀ d ∈ declarations n, d ∈ Γ) (hw : Represents ρ w) (h : terms.Agrees Γ ρ x.active values) :
    Holds Γ ρ (rfAssertions sites x terms) ↔
      ∀ r, ((decodedFixed sites x values).witness w).checkRead x.active r = true :=
  Proofs.Cerberus.Bmc.ScalarRfSmt.rf_holds_iff sites x hd hw h

/-- Separate the fixed witness/CAT block from the decoded selected value
check, without requiring a body copy table. -/
theorem passes_iff_gate {n : Nat} (sites : Sites n) (x : Fixed n) (w : Choices n)
    (values : ScalarValues n) : Passes (decodedFixed sites x values) w ↔
      Passes (gateFixed sites x) w ∧ ∀ r, ((decodedFixed sites x values).witness w).checkRead x.active r = true :=
  Proofs.Cerberus.Bmc.ScalarRfSmt.passes_split sites x w values

/-- Joint satisfaction in one model, with the witness and value blocks in
their respective declaration contexts. All non-value witness and ordinary
CAT checks are inherited from the existing fixed script. -/
theorem joint_holds_iff {σ : Type} {m : CoreActionMetadata.Generated σ} {raw : Edges}
    (table : CopyTable m raw) (v : σ) (sites : Sites (ids m.preexec).length) (x : Fixed (ids m.preexec).length)
    {terms : Inputs (ids m.preexec).length} {Γ : List (String × Ty)} {ρ : Model}
    {w : Choices (ids m.preexec).length} {values : ScalarValues (ids m.preexec).length}
    (hd : ∀ d ∈ declarations (ids m.preexec).length, d ∈ Γ)
    (ht : (Γ.all fun d => (ρ d.1).hasSort d.2) = true) (hw : Represents ρ w)
    (ha : x.active = fun i => activeB m.preexec v (actionId m.preexec i))
    (h : terms.Agrees Γ ρ x.active values) : JointHolds table sites x terms Γ ρ ↔
      Passes (decodedFixed sites x values) w ∧ values.Copies x.active table.pairs :=
  Proofs.Cerberus.Bmc.ScalarRfSmt.joint_holds_iff table v sites x hd ht hw ha h

end Silmaril.Cerberus.Bmc.ScalarRfSmt
