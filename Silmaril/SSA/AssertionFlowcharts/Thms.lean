module

public import Silmaril.SSA.AssertionFlowcharts.Defs
import Silmaril.Proofs.SSA.AssertionFlowcharts.Invariant
import Silmaril.Proofs.SSA.AssertionFlowcharts.Repair

/-!
# Neel Krishnaswami's flowchart completeness question

See the [guide](README.md) for the precise version of C3 studied here.
-/

public section

namespace Silmaril.SSA.AssertionFlowcharts

open _root_.SSA Ref AssertionCompleteness

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {sg : Specs I} {e : EffAlg I}

/-- All C3 equations preserve silent return, even with arbitrary
intermediate terms, model-specific entailments and guarded simulation.
The hypotheses are exactly those of the pinned `Ref.Der.sound`. -/
theorem control_preserves_return
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hsp : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (hax : ∀ {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) (r s : RTm I Γ l .reg) (P : Assn I Γ),
      sg.ax L r s P → EqReg L r s P)
    {j : Judg I e} {d : Der sg e j} (h : ControlEq d) : PreservesReturn j :=
  Proofs.preserves (Der.sound hE hI hW1 hW2 hsp hax) h

theorem op_ne_ret {Γ : Ctx S} {l : S.LTy} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (r : RTm I (S.etrg f :: Γ) l .reg) (γ : I.env Γ) (y : I.lab l) :
    (RTm.op f v r).den γ ≠ Tree.ret y :=
  Proofs.op_ne_ret f v r γ y

variable {Γ : Ctx S} {A : S.Ty} {r s : RTm I Γ (.arr A) .reg}
    {P : Assn I Γ} {v u : Tm S .pure Γ A}

/-- Conditional equality of pure arguments suffices, using only value rewrite. -/
theorem jump_control {Q : Assn I (A :: Γ)} (hv : P.Entails (Q.subst v))
    (h : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val u γ) :
    ∃ d : Der sg e (.eqReg (.arr A Q .one) (.app .stoup v) (.app .stoup u) P),
      ControlEq d :=
  Proofs.jump_control hv h

/-- Normalize using only C3 and discard. There is no bound on the
control graph, and no hypothesis of a semantic equation. -/
theorem normalize (one : ∀ Δ, e.fx (e.one (Γ := Δ)) = Fx.one) (hr : ReturnsValue sg e r P v) :
    Repaired sg e (.arr A .top .one) r (.app .stoup v) P :=
  Proofs.normalize one hr

/-- Unit needs no value annotation. Any exit assertion suffices. -/
theorem returns_unit {t : RTm I Γ (.arr .unit) .reg} {Q : Assn I (.unit :: Γ)} {ε : e.E Γ}
    (ht : Der sg e (.reg .tot (.arr .unit Q .one) t P ε)) (ro : e.pred .ro ε) :
    ReturnsValue sg e t P .unit :=
  ⟨Q, ε, ht, ro, fun _ _ _ => rfl⟩

/-- Relative completeness for total read-only regions with pure
descriptions of their results. Both safety typings are part of validity. -/
theorem complete (one : ∀ Δ, e.fx (e.one (Γ := Δ)) = Fx.one)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 N W) (hW2 : NomSepAlg.W2 N W)
    (hsp : ∀ f, (sg.sp f).Valid (sg.fresh f))
    (hax : ∀ {Δ : Ctx S} {l : S.LTy} (L : LTyR I Δ l) (t t' : RTm I Δ l .reg) (Q : Assn I Δ),
      sg.ax L t t' Q → EqReg L t t' Q)
    (hr : ReturnsValue sg e r P v) (hs : ReturnsValue sg e s P u) :
    Repaired sg e (.arr A .top .one) r s P ↔ EqReg (.arr A .top .one) r s P :=
  Proofs.complete one (Der.sound hE hI hW1 hW2 hsp hax) hr hs

end Silmaril.SSA.AssertionFlowcharts
