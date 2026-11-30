module

public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Rounds
import Silmaril.Proofs.Computability.BusyBeaver.Composition.BlankMachine
import Silmaril.Proofs.Computability.BusyBeaver.Composition.FiniteSupport
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Indexing
import Silmaril.Computability.BusyBeaver.Thms

public section

namespace Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs

open Turing

theorem compose_firstHalt (g : Gate) (p q : Program) (fuel : Nat) :
    (p.compose g q).machine.FirstHalt fuel ↔
      (blankMachine (tm0 g p.machine q.machine) marker).FirstHalt fuel := by
  let _ := alphabetEq (Fin (p.maxSymbol + 1)) (Fin (q.maxSymbol + 1))
  let _ := tm0LabelEq g p.machine q.machine
  exact indexed_firstHalt (blankMachine (tm0 g p.machine q.machine) marker)
    (controls (controlLabels g p.machine q.machine)) (symbols _ _)
    (controls_closed _ _ (controlLabels_support g p.machine q.machine) _)
    (fun a => List.mem_cons_of_mem _ (symbols_complete a)) fuel

theorem compose_tm0_dom (g : Gate) (p q : Program) :
    (p.compose g q).machine.haltTime.Dom ↔
      (TM0.eval (tm0 g p.machine q.machine) [marker]).Dom := by
  rw [← blankMachine_dom, Machine.haltTime_dom_iff, Machine.haltTime_dom_iff]
  exact exists_congr (compose_firstHalt g p q)

theorem compose_tm2_dom (g : Gate) (p q : Program) :
    (p.compose g q).machine.haltTime.Dom ↔
      (TM2.eval (tm2 g p.machine q.machine) (false, false) []).Dom := by
  rw [compose_tm0_dom, tm0, TM1to0.tr_eval]
  exact TM2to1.tr_eval_dom (tm2 g p.machine q.machine) (false, false) []

theorem haltAnd_dom (p q : Program) :
    (p.haltAnd q).machine.haltTime.Dom ↔ p.machine.haltTime.Dom ∧ q.machine.haltTime.Dom :=
  (compose_tm2_dom .both p q).trans (Composition.Proofs.both_dom p.machine q.machine)

theorem haltOr_dom (p q : Program) :
    (p.haltOr q).machine.haltTime.Dom ↔ p.machine.haltTime.Dom ∨ q.machine.haltTime.Dom :=
  (compose_tm2_dom .either p q).trans (Composition.Proofs.either_dom p.machine q.machine)

theorem compose_haltWithin_tm0 (g : Gate) (p q : Program) (steps : Nat)
    (h : tm0HaltsIn g p.machine q.machine steps) :
    ∃ t, (p.compose g q).machine.haltWithin (2 * steps + 3) = some t := by
  obtain ⟨c, hr, ht⟩ := h
  obtain ⟨t, hbound, hhalt⟩ := blankMachine_halt_bound (tm0 g p.machine q.machine)
    marker steps c hr ht
  refine ⟨t, (Machine.haltWithin_realizes _ _ _).mpr ⟨?_, hbound⟩⟩
  exact (Machine.mem_haltTime_iff _ _).mpr ((compose_firstHalt g p q t).mpr hhalt)

end Silmaril.Computability.BusyBeaver.Composition.Compiler.Proofs
