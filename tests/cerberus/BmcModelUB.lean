module

import Silmaril.Cerberus.Bmc.GenericExtraction.ModelUB.Thms

namespace Silmaril.Tests.Cerberus.BmcModelUB

open Silmaril.Cerberus.Bmc
open Cat ConcreteRC11 GenericExtraction GenericExtraction.ModelUB Preexec

-- Two unordered, non-atomic stores on the same location. The valuation controls
-- only the guard on the second action; the carrier and candidate stay fixed.
private def pre : Preexecution Bool :=
  ⟨[], [⟨31, .pos, fun _ => true, "left"⟩, ⟨74, .pos, id, "right"⟩], [], [], [], [], []⟩

private def candidate : Candidate 2 :=
  { event := fun i => ⟨.ordinary i.val, .store .na⟩
    sameLoc := fun _ _ => true
    rfInv := fun _ => 0
    coClock := fun i => Int.ofNat i.val + 1
    value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩ }

private def readout (enabled : Bool) : Readout 2 :=
  ⟨fun i => (i == 0) || enabled, fun a b => enabled && (a != b)⟩

private theorem agrees (enabled : Bool) : Agrees (readout enabled) (candidate.envForRC11 pre enabled false) := by
  constructor
  · apply funext
    cases enabled <;> simp only [Fin.forall_fin_two] <;> decide
  · apply funext; intro a; apply funext
    revert a
    cases enabled <;> simp only [Fin.forall_fin_two] <;> decide

private def report (enabled : Bool) : Report 2 :=
  ((RC11.program.run (candidate.envForRC11 pre enabled false)).toOption).getD
    ⟨[], [], [], fun _ _ => false⟩

example : ubView (extract pre true candidate false) = some ([("race", [(31, 74), (74, 31)])], false) :=
  (checked_projection pre true candidate false (readout true) (report true) (agrees true) rfl).2

-- The inactive valuation still passes consistency, with an empty UB report.
example : ubView (extract pre false candidate false) = some ([("race", [])], true) :=
  (checked_projection pre false candidate false (readout false) (report false) (agrees false) rfl).2

-- A true raw cell alone is insufficient: the mask suppresses inactive endpoints.
example : edges pre candidate false { readout false with raceTrue := fun a b => a != b } = [] := by
  decide

-- A stale guard table cannot justify extraction, even with the right race table.
example : ¬ Agrees { readout false with guardTrue := fun _ => true }
    (candidate.envForRC11 pre false false) := by
  intro h
  have bad := congrFun h.guard (1 : Fin 2)
  cases bad

end Silmaril.Tests.Cerberus.BmcModelUB
