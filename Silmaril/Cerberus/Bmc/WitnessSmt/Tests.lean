module

import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.Script

namespace Silmaril.Cerberus.Bmc.WitnessSmt.Tests

open Cat Silmaril.Logic.Smt

private def inputs : Fixed 2 where
  event i := if i = 0 then ⟨.initial, .store .relaxed⟩ else ⟨.ordinary 1, .load .relaxed⟩
  active _ := true
  sameLoc r s := r == 1 && s == 0
  value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none,
    fun r s => r == 1 && s == 0⟩
  structural _ _ _ := false

private def choices : Choices 2 := ⟨fun _ => 0, fun i => i.val⟩

-- A clock with the wrong sort does not affect selector bounds. Range alone
-- cannot replace representation, even though readInt defaults to zero.
private def badClock : Model := fun s => if nameIndex s = 1 then .bool false else .int 0

example : @InRange 1 badClock ∧ ¬ ∃ w : Choices 1, Represents badClock w := by
  constructor
  · intro i
    simp [readInt, badClock]
  · rintro ⟨w, hw⟩
    have hc := hw.clock 0
    simp [badClock] at hc

-- The empty carrier constrains no cells, even in a Boolean-only model.
example (ρ : Model) (w : Choices 0) : WellTyped 0 ρ :=
  ((encode_represents w).of_agrees (τ := ρ) (by simp [FiniteGuarded.Staged.Agrees, declarations])).wellTyped

-- The initial store supplies the active read, using directional location and value facts.
example : (script inputs).Sat := by
  apply (script_sat_iff inputs).mpr
  exact ⟨choices, rfl, [true, true, true, true, true], rfl, rfl⟩

private def invalidSource : Term := bin .eq (rfTerm (1 : Fin 2)) (.int 1)
private def forcedInvalid : Script := CatSmt.script (declarations 2) (assertions inputs ++ [invalidSource])

-- The forced selector is in range but points to the read itself, not a writer.
example : ¬ forcedInvalid.Sat := by
  rintro ⟨ρ, hm⟩
  have h := Proofs.holds_terms.mp hm
  have hbase : (script inputs).Holds ρ := Proofs.holds_terms.mpr
    ⟨h.1, fun t ht => h.2 t (List.mem_append_left _ ht)⟩
  obtain ⟨hr, hw, hp⟩ := decode_of_holds hbase
  let w := decode ρ hr
  have hterm := h.2 invalidSource (List.mem_append_right _ (by simp))
  have hval := Proofs.evEq (Proofs.evalRf hw (1 : Fin 2)) (b := .int 1) rfl
  change invalidSource.eval (declarations 2) ρ = some (.bool (decide (((w.rf 1).val : Int) = 1))) at hval
  rw [hval] at hterm
  have hs : w.rf 1 = 1 := by
    apply Fin.ext
    have hz : ((w.rf 1).val : Int) = 1 := by simpa using hterm
    exact Int.ofNat_inj.mp (show ((w.rf 1).val : Int) = ((1 : Nat) : Int) from hz)
  have hcheck := hp.1
  rw [BaseWitness.Witness.check, Bool.and_eq_true, Bool.and_eq_true] at hcheck
  have bad := List.all_eq_true.mp hcheck.1.1 (1 : Fin 2) (Cat.mem_vertices _)
  have hv := (BaseWitness.checkRead_iff (inputs.witness w) inputs.active 1).mp bad ⟨rfl, rfl⟩
  have hwrite := hv.1
  change (inputs.kind (w.rf 1)).isWrite = true at hwrite
  rw [hs] at hwrite
  exact Bool.noConfusion hwrite

end Silmaril.Cerberus.Bmc.WitnessSmt.Tests
