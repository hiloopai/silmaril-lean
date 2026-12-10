module

import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Thms

namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Tests

open Core Core.Dynamics Preexec PreexecSmt.FiniteValuations Silmaril.Logic.Smt

-- Same pointer key under different display names. The flag is a distinct local.
private def p : Profile Unit where
  binder := ⟨⟨[]⟩, 6, .id "arg"⟩
  ptr := ⟨⟨[]⟩, 6, .none⟩
  flag := ⟨⟨[]⟩, 7, .none⟩
  same := rfl
  distinct := by decide
  input := ⟨17, ⟨48⟩, 4, 4, -3, by decide, by decide⟩
  target := ⟨4, by decide, -2147483648, 2147483647, by decide⟩
  width := rfl
  bounded := by decide
  loc := .unknown
  payload := ()

example : (ScalarParamInit.generate (parameter p.binder) p.input (bindings [p.flag]) p.source.expr deps).map
    (fun g => (ids g.preexec, g.row.span.max.index)) = some ([0, 2], 51) := by
  rw [generation]
  rfl

example (file : Program) : ∃ ρ, p.atInput (-3) true ρ ∧
    InitializedGuardReadout.Trace file 1 (fun _ => none) (p.env true) [] p.source.expr
      [(([0], p.source.load), p.env true)] ∧
    ∃ hr : @WitnessSmt.InRange 2 ρ, let w := WitnessSmt.decode ρ hr
      w.rf 1 = 0 ∧ w.clock 0 = 0 ∧ w.clock 1 = 1 ∧
      (((p.metadata (-3)).fixed fun _ => true).witness w).rf (0 : Fin 2) (1 : Fin 2) = true := by
  obtain ⟨ρ, hm, src, hr, hw, _⟩ := active_witness p file 0
  obtain ⟨_, _, body⟩ := src.body
  refine ⟨ρ, hm, (body.trace _).mpr rfl, hr, ?_⟩
  rw [hw]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- Neither self-RF nor an ordinary clock of zero can decode from a true model.
example (ρ : Model) (h : p.atInput (-3) true ρ) (hr : @WitnessSmt.InRange 2 ρ) :
    (WitnessSmt.decode ρ hr).rf 1 ≠ 1 ∧ (WitnessSmt.decode ρ hr).clock 1 ≠ 0 := by
  obtain ⟨_, out⟩ := outcome p h
  rw [(out.selected rfl).1]
  exact ⟨by decide, ne_of_gt out.clocks.2⟩

example : ¬ ∃ ρ, p.atInput 4 true ρ :=
  fun h => (by decide : (4 : Int) ≠ -3) ((sat_iff p 4 true).mp h rfl)

-- The mismatched observation is unused off-path. The total selector still
-- points to the initializer, but there is no active RF edge or load visit.
example (file : Program) : ∃ ρ, p.atInput 4 false ρ ∧
    InitializedGuardReadout.Trace file 1 (fun _ => none) (p.env false) [] p.source.expr [] ∧
    (ids p.generated.preexec).filter (activeB p.generated.preexec (Selected.decodeTags 1 ρ)) = [0] ∧
    ∃ hr : @WitnessSmt.InRange 2 ρ, let w := WitnessSmt.decode ρ hr
      let x := (p.metadata 4).fixed (fun _ => false)
      w.rf 1 = 0 ∧ ((x.witness w).rf.guard x.active) (0 : Fin 2) (1 : Fin 2) ≠ true := by
  obtain ⟨ρ, hm, hr, hw⟩ := witness p 4 false (by simp)
  have src := sourceFacts p file 0 hm.2
  obtain ⟨_, _, body⟩ := src.body
  obtain ⟨_, out⟩ := outcome p hm
  exact ⟨ρ, hm, (body.trace _).mpr rfl, src.active, hr, congrArg (fun w => w.rf 1) hw,
    fun h => Bool.false_ne_true (((out.edge 0 1).mp h).1)⟩

-- Bare satisfiability of this same script cannot force the supplied input.
example : ∃ ρ, (Selected.script (p.metadata (-3))).Holds ρ ∧ ¬ p.atInput (-3) true ρ := by
  obtain ⟨ρ, hm, _⟩ := witness p (-3) false (by simp)
  exact ⟨ρ, hm.1, fun on => Bool.false_ne_true (Silmaril.Logic.Smt.Val.bool.inj (hm.2.symm.trans on.2))⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Tests
