module

public import Silmaril.Computability.Halting.Examples.Defs
public import Silmaril.Computability.Halting.Thms
public import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.Halting.Examples

@[expose] public section

namespace Silmaril.Computability.Halting.Examples

open Silmaril.Logic.Halting.Catalogue
open Cslib (SKI)
open Nat.Partrec (Code)

theorem codeZero_eval : Code.evaln 1 .zero 0 = some 0 := by simp [Code.evaln.eq_2]

def encodedZero_witness : BoundedWitness encodedZero 1 :=
  ⟨(1, 0), by
    change (Code.ofNatCode (Code.encodeCode .zero)).evaln 1 0 = some 0
    simpa only [← Code.ofNatCode_eq, ← Code.encodeCode_eq, Denumerable.ofNat_encode]
      using codeZero_eval, Nat.le_refl _⟩

def codeZero_witness : BoundedWitness codeZero 1 :=
  ⟨(1, 0), codeZero_eval, Nat.le_refl _⟩

/-- The literal target trace contains exactly three SKI contractions. -/
theorem skiZero_trace : Relation.RelatesInSteps SKI.Red (codeToSKI .zero 0) .K 3 :=
  Silmaril.Proofs.Computability.Halting.Examples.skiZero_trace

def skiZero_witness : BoundedWitness skiZero 3 :=
  ⟨(.K, 3), ⟨skiZero_trace, trivial⟩, Nat.le_refl _⟩

theorem loop_nonhalting : ¬ loop.Halts :=
  Silmaril.Proofs.Computability.Halting.Examples.loop_nonhalting

theorem twoSuccessors_miss : ¬ twoSuccessors.HaltsWithin 1 :=
  Silmaril.Proofs.Computability.Halting.Examples.twoSuccessors_miss

def twoSuccessors_witness : BoundedWitness twoSuccessors 2 :=
  ⟨(2, 2), by simp [twoSuccessors, codePoint, formats, partrec, Code.evaln.eq_7,
    Code.evaln.eq_3], Nat.le_refl _⟩

/-- The machine first halts on its sixth attempted instruction from the blank tape. -/
theorem busyBeaverTwo_firstHalt : busyBeaverTwo.machine.FirstHalt 6 :=
  (busyBeaverTwo.machine.mem_haltTime_iff 6).mp
    ((busyBeaverTwo.machine.haltWithin_realizes 6 6).mp (by decide +kernel)).1

def busyBeaverTwo_witness : BoundedWitness busyBeaverTwoPoint 6 :=
  ⟨(6 : Nat), busyBeaverTwo_firstHalt, Nat.le_refl _⟩

theorem encodedZero_sameBounds : encodedZero.SameBounds codeZero := encoded_sameBounds .zero 0

theorem zeroBound_sound (n : Nat) (h : codeZero.HaltsWithin n) : skiZero.HaltsWithin (n + 2) :=
  Silmaril.Proofs.Computability.Halting.Examples.zeroBound_sound n h

/-- For this pair, a successful Code budget is at least one and SKI has a three-step run. -/
def zeroBound : BoundMap codeZero skiZero where
  translate n := n + 2
  sound := zeroBound_sound

def encodedZeroBound : BoundMap encodedZero skiZero :=
  encodedZero_sameBounds.forward.comp zeroBound

def encodedToCode : Edge encodedZero codeZero :=
  .equivalence encodedZero_sameBounds.equivalent
    (some encodedZero_sameBounds.forward) (some encodedZero_sameBounds.backward)

def codeToSKIZero : Edge codeZero skiZero :=
  .implication (codeToSKI_implies .zero 0) (some zeroBound)

/-- Checked examples, including the bounded miss and subsequent success for the same point. -/
def catalogue : Table formats where
  rows := #[
    ⟨"numeric.zero", encodedZero, .haltedWithin 1 encodedZero_witness⟩,
    ⟨"code.zero", codeZero, .haltedWithin 1 codeZero_witness⟩,
    ⟨"ski.zero", skiZero, .haltedWithin 3 skiZero_witness⟩,
    ⟨"urm.loop", loop, .nonhalting loop_nonhalting⟩,
    ⟨"code.two-successors.fuel-one", twoSuccessors, .unknown (some ⟨1, twoSuccessors_miss⟩)⟩,
    ⟨"code.two-successors.fuel-two", twoSuccessors, .haltedWithin 2 twoSuccessors_witness⟩,
    ⟨"tm.bb2", busyBeaverTwoPoint, .haltedWithin 6 busyBeaverTwo_witness⟩]
  links := [
    ⟨"numeric-to-code.zero", 0, 1, encodedToCode⟩,
    ⟨"code-to-ski.zero", 1, 2, codeToSKIZero⟩,
    ⟨"numeric-to-ski.zero", 0, 2, encodedToCode.trans codeToSKIZero⟩]

end Silmaril.Computability.Halting.Examples
