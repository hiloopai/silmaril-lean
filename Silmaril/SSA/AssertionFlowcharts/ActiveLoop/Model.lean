module

public import Silmaril.SSA.AssertionFlowcharts.ActiveLoop.Defs
public import Silmaril.SSA.Krishnaswami.Par.Acts.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.ActiveLoop.Local

/-! The separating model satisfies the pinned soundness and locality hypotheses. -/

@[expose] public section

namespace Silmaril.SSA.AssertionFlowcharts.ActiveLoop

open _root_.SSA Ref Nom

theorem tick_step (w : Cell) :
    model.mach.step ⟨.tick, .unit⟩ w = some {Res.mk ∅ (PUnit.unit, w.flip)} := rfl

theorem Cell.flip_ne (w : Cell) : w.flip ≠ w := Proofs.changed w

theorem tick_deterministic : model.Deterministic .tick := Proofs.deterministic

theorem tick_not_readOnly : ¬ model.ReadOnly .tick := Proofs.not_readOnly

theorem equivariant : machine.Equivariant := Proofs.equivariant

theorem noInvent : machine.NoInvent := Proofs.noInvent

theorem w1 : NomSepAlg.W1 ℕ Cell := Proofs.w1

theorem w2 : NomSepAlg.W2 ℕ Cell := Proofs.w2

theorem spec_valid (f) : ((specs model).sp f).Valid False := Proofs.valid f

theorem localAct (a : (actSigOf sig base).Act) : machine.LocalAct a := Proofs.localAct a

/-- The port's three predicates as effects. Tick is deterministic
and nonblocking, and makes no read-only guarantee. -/
def effects : EffAlg model where
  E _ := Fx
  one := .one
  seq := Fx.both
  join := Fx.both
  star := id
  act f _ := match f with | .tick => .detNb | .choose => .none
  inhale := .none
  exhale := .detNb
  observe := .one
  new := .detNb
  par := .none
  wk := id
  le _ := Fx.le
  pred π ε := ε.has π
  pred_seq _ _ _ := Fx.has_both.mp
  pred_join _ _ _ := Fx.has_both.mp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h := h.has
  ro_act f _ h := by cases f <;> exact h.elim
  det_act f _ h := by cases f; exact tick_deterministic; exact h.elim
  not_inhale := Fx.not_has_none
  not_ro_exhale := id
  not_ro_new := id
  not_par := Fx.not_has_none

end Silmaril.SSA.AssertionFlowcharts.ActiveLoop
