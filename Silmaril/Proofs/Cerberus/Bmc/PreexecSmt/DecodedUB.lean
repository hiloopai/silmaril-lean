module

public import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Defs
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
import Silmaril.Cerberus.Bmc.CatSmt.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Proofs

open Cat CatSmt ConcreteRC11 Preexec PreexecCat WitnessSmt GenericExtraction.ModelUB Silmaril.Logic.Smt

variable {σ : Type} {p : Preexecution σ}

theorem eval_cells (m : Metadata p) (v : σ) (display : Bool) {ρ : Model} {w : Choices (ids p).length}
    (hw : Represents ρ w) :
    let x := m.fixed v
    let η := (m.candidate w).envForRC11 p v display
    (∀ a, ((catInputs x).active a).eval (declarations (ids p).length) ρ = some (.bool (η.active a))) ∧
    (∀ a b, (raceCells x a b).eval (declarations (ids p).length) ρ = some (.bool (RC11.matrix η "race" a b))) := by
  let η := (m.candidate w).envForRC11 p v display
  let x := m.fixed v
  have hi := WitnessSmt.interprets_append hw x []
  rw [List.append_nil, PreexecSmt.env_eq m v w display] at hi
  have he : Interprets (declarations (ids p).length) ρ (catInputs x) η := ⟨hi.active, hi.set, hi.rel⟩
  refine ⟨he.active, fun a b => ?_⟩
  have hb := eval_compileNamed he RC11.program (.ordinary "race") a b
  change Except.ok ((raceCells x a b).eval (declarations (ids p).length) ρ) =
    Except.ok (some (.bool (RC11.matrix η "race" a b))) at hb
  exact Except.ok.inj hb

theorem agrees (m : Metadata p) (v : σ) (display : Bool) {ρ : Model} {w : Choices (ids p).length}
    (hw : Represents ρ w) : Agrees (readout (m.fixed v) ρ) ((m.candidate w).envForRC11 p v display) := by
  obtain ⟨hg, hb⟩ := eval_cells m v display hw
  constructor
  · funext a
    simp only [readout, hg]
    cases ((m.candidate w).envForRC11 p v display).active a <;> rfl
  · funext a b
    simp only [readout, hb]
    cases RC11.matrix ((m.candidate w).envForRC11 p v display) "race" a b <;> rfl

theorem extract_of_holds (m : Metadata p) (v : σ) (hp : m.checkPartition = true) (display : Bool)
    {ρ : Model} (hm : (m.script v).Holds ρ) :
    ∃ hr : @InRange (ids p).length ρ,
      let c := m.candidate (decode ρ hr)
      let es := edges p c display (readout (m.fixed v) ρ)
      ubView (GenericExtraction.extract p v c display) = some ([("race", es)], es.isEmpty) := by
  obtain ⟨hr, hrep, hpasses⟩ := WitnessSmt.decode_of_holds hm
  obtain ⟨r, hrun, hcons⟩ := checked_of_passes m v hp (decode ρ hr) display hpasses
  refine ⟨hr, ?_⟩
  simpa only [hcons, ite_true] using
    (checked_projection p v _ display _ r (agrees m v display hrep) hrun).2

end Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Proofs
