module

import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.DecodedUB.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Logic.BoolDomain.Thms

namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Tests

open Cat ConcreteRC11 Preexec PreexecCat GenericExtraction.ModelUB Silmaril.Logic.Smt

-- The two-action fixture (write 41, read 92), with the read guarded by key 0 of a
-- one-key Boolean valuation, so the exhaustive domain is exactly {true, false}.
private def p : Preexecution (Fin 1 → Bool) :=
  { initialActions := []
    actions := [⟨41, .pos, fun _ => true, "write"⟩, ⟨92, .pos, fun v => v 0, "read"⟩]
    po := [], asw := [], addr := [], data := [], ctrl := [] }

private def m : Metadata p where
  event i := if i.val = 0 then ⟨.ordinary 6, .store .na⟩ else ⟨.ordinary 5, .load .na⟩
  sameLoc _ _ := true
  value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩

private def choices : WitnessSmt.Choices (ids p).length :=
  ⟨fun _ => ⟨0, by decide⟩, fun i => i.val + 1⟩

private abbrev ρ := WitnessSmt.encode choices
private def on : Fin 1 → Bool := fun _ => true
private def off : Fin 1 → Bool := fun _ => false

private theorem fixed_holds_on : (m.script on).Holds ρ :=
  (WitnessSmt.script_holds_iff (m.fixed on) (WitnessSmt.encode_wellTyped choices)
    (WitnessSmt.encode_represents choices)).mpr ⟨rfl, [true, true, true, true, true], rfl, rfl⟩

private theorem fixed_holds_off : (m.script off).Holds ρ :=
  (WitnessSmt.script_holds_iff (m.fixed off) (WitnessSmt.encode_wellTyped choices)
    (WitnessSmt.encode_represents choices)).mpr ⟨rfl, [true, true, true, true, true], rfl, rfl⟩

-- Ambiguity in the existing untagged union: one model satisfies both branches.
example : (FiniteValuations.script m (Logic.boolDomain 1)).Holds ρ ∧ (m.script on).Holds ρ ∧
    (m.script off).Holds ρ :=
  ⟨(FiniteValuations.holds_iff m _ ρ).mpr ⟨on, Logic.mem_boolDomain on, fixed_holds_on⟩,
    fixed_holds_on, fixed_holds_off⟩

-- Resolution: two tag bindings of the same witness cells give two models of the
-- tagged script, each selecting exactly its own valuation.
private abbrev τOn := encodeTags ρ on
private abbrev τOff := encodeTags ρ off

private abbrev Same (τ : Model) := FiniteGuarded.Staged.Agrees (WitnessSmt.declarations (ids p).length) ρ τ

private theorem holdsOn : (script m).Holds τOn ∧ decodeTags 1 τOn = on ∧ Same τOn := extend m fixed_holds_on
private theorem holdsOff : (script m).Holds τOff ∧ decodeTags 1 τOff = off ∧ Same τOff :=
  extend m fixed_holds_off

example : (script m).Holds τOn ∧ decodeTags 1 τOn = on ∧ (script m).Holds τOff ∧ decodeTags 1 τOff = off ∧
    decodeTags 1 τOn ≠ decodeTags 1 τOff :=
  ⟨holdsOn.1, holdsOn.2.1, holdsOff.1, holdsOff.2.1, by
    rw [holdsOn.2.1, holdsOff.2.1]
    intro h
    exact absurd (congrFun h 0) (by decide)⟩

-- Restriction returns each tagged model to the existing union unchanged.
example : (FiniteValuations.script m (Logic.boolDomain 1)).Holds τOn := restrict m holdsOn.1

/-! Same-model readout at the decoded valuation. -/

private theorem represents_of_agrees {τ : Model}
    (h : FiniteGuarded.Staged.Agrees (WitnessSmt.declarations (ids p).length) ρ τ) :
    WitnessSmt.Represents τ choices := by
  have mem (k : Nat) (hk : k < (ids p).length + (ids p).length) : (WitnessSmt.name k, Ty.int) ∈
      WitnessSmt.declarations (ids p).length := List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩
  exact ⟨fun i => (h _ (mem i.val (by omega))).trans ((WitnessSmt.encode_represents choices).rf i),
    fun i => (h _ (mem (_ + i.val) (by omega))).trans ((WitnessSmt.encode_represents choices).clock i)⟩

private theorem represents_unique {n : Nat} {τ : Model} {w w' : WitnessSmt.Choices n}
    (h : WitnessSmt.Represents τ w) (h' : WitnessSmt.Represents τ w') : w = w' := by
  obtain ⟨rf, clock⟩ := w
  obtain ⟨rf', clock'⟩ := w'
  have hrf : rf = rf' := funext fun i => Fin.ext (by
    have := (h.rf i).symm.trans (h'.rf i)
    simp only [Val.int.injEq] at this
    omega)
  have hclock : clock = clock' := funext fun i => by
    have := (h.clock i).symm.trans (h'.clock i)
    simpa only [Val.int.injEq] using this
  rw [hrf, hclock]

private theorem edges_on {τ : Model} (hw : WitnessSmt.Represents τ choices) :
    edges p (m.candidate choices) false (DecodedUB.readout (m.fixed on) τ) = [(41, 92), (92, 41)] := by
  have ha := DecodedUB.agrees m on false hw
  simp only [edges, ha.guard, ha.race]
  decide

private theorem edges_off {τ : Model} (hw : WitnessSmt.Represents τ choices) :
    edges p (m.candidate choices) false (DecodedUB.readout (m.fixed off) τ) = [] := by
  have ha := DecodedUB.agrees m off false hw
  simp only [edges, ha.guard, ha.race]
  decide

/-- At the decoded valuation, the same model's readout drives the extracted view. -/
private theorem view {τ : Model} (v : Fin 1 → Bool) (h : (script m).Holds τ) (hd : decodeTags 1 τ = v)
    (hagree : Same τ) :
    ubView (GenericExtraction.extract p v (m.candidate choices) false) =
      some ([("race", edges p (m.candidate choices) false (DecodedUB.readout (m.fixed v) τ))],
        (edges p (m.candidate choices) false (DecodedUB.readout (m.fixed v) τ)).isEmpty) := by
  obtain ⟨-, hr, hrep, -, -, hub⟩ := extract_of_holds m rfl false h
  have hdec := represents_unique hrep (represents_of_agrees hagree)
  subst hd
  dsimp only at hub
  rw [hdec] at hub
  exact hub

-- The same witness cells, now with the valuation fixed by each model's tag cell:
-- a race at `on`, none at `off`. The race report is term evaluation at the
-- decoded valuation, not a declared output.
example : ubView (GenericExtraction.extract p (decodeTags 1 τOn) (m.candidate choices) false) =
    some ([("race", [(41, 92), (92, 41)])], false) := by
  rw [holdsOn.2.1, view on holdsOn.1 holdsOn.2.1 holdsOn.2.2,
    edges_on (represents_of_agrees holdsOn.2.2)]
  rfl

example : ubView (GenericExtraction.extract p (decodeTags 1 τOff) (m.candidate choices) false) =
    some ([("race", [])], true) := by
  rw [holdsOff.2.1, view off holdsOff.1 holdsOff.2.1 holdsOff.2.2,
    edges_off (represents_of_agrees holdsOff.2.2)]
  rfl

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Tests
