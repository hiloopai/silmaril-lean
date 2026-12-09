module

public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Defs
import Silmaril.Proofs.Cerberus.Bmc.PreexecSmt.DecodedUB

@[expose] public section

namespace Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB

open Cat ConcreteRC11 Preexec PreexecCat WitnessSmt GenericExtraction.ModelUB Silmaril.Logic.Smt

variable {σ : Type} {p : Preexecution σ}

/-- Every guard and race cell evaluates to a Boolean in a representing model.
In particular, the readout never turns a failed cell evaluation into evidence. -/
theorem eval_cells (m : Metadata p) (v : σ) (display : Bool) {ρ : Model} {w : Choices (ids p).length}
    (hw : Represents ρ w) :
    let x := m.fixed v
    let η := (m.candidate w).envForRC11 p v display
    (∀ a, ((catInputs x).active a).eval (declarations (ids p).length) ρ = some (.bool (η.active a))) ∧
    (∀ a b, (raceCells x a b).eval (declarations (ids p).length) ρ = some (.bool (RC11.matrix η "race" a b))) :=
  Proofs.eval_cells m v display hw

/-- The bounded witness model determines agreeing guard and race readouts; no
separate agreement with an externally supplied table is needed. -/
theorem agrees (m : Metadata p) (v : σ) (display : Bool) {ρ : Model} {w : Choices (ids p).length}
    (hw : Represents ρ w) : Agrees (readout (m.fixed v) ρ) ((m.candidate w).envForRC11 p v display) :=
  Proofs.agrees m v display hw

/-- Extract the race report from the same satisfying model that supplies the
candidate's choices. The script enforces ordinary CAT checks, not race freedom. -/
theorem extract_of_holds (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    {ρ : Model} (hm : (m.script v).Holds ρ) :
    ∃ hr : @InRange (ids p).length ρ,
      let c := m.candidate (decode ρ hr)
      let es := edges p c display (readout (m.fixed v) ρ)
      ubView (GenericExtraction.extract p v c display) = some ([("race", es)], es.isEmpty) :=
  Proofs.extract_of_holds m v hp display hm

end Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB
