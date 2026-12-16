module

public import Silmaril.SSA.KrishnaswamiDec16.Run.SysFirst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Run.SysFirst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/SysFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

namespace Sys3

variable {St : Type*} (W : Sys3 St)

variable {W}

/-- **A finite run has a first step of the second kind, or none.** -/
theorem reach_first {s w : St} (h : W.joined.Reach s w) :
    W.alone.Reach s w ∨ ∃ s₁ s₂, W.alone.Reach s s₁ ∧ W.b s₁ s₂ ∧ W.joined.Reach s₂ w :=
  proof_reach_first h

/-- **A divergence has a first step of the second kind, or none**, or a thread of the second
kind comes to `⊥` before it takes a step. -/
theorem div_first {s : St} (h : W.joined.Div s) :
    W.alone.Div s ∨ ∃ s₁, W.alone.SReach s s₁ ∧
      (W.bot₂ s₁ ∨ ∃ s₂, W.b s₁ s₂ ∧ W.joined.Div s₂) :=
  proof_div_first h

/-- **An infinite run has a first step of the second kind, or none.** -/
theorem inf_first {s : St} (h : W.joined.Inf s) :
    W.alone.Inf s ∨ ∃ s₁ s₂, W.alone.Reach s s₁ ∧ W.b s₁ s₂ ∧ W.joined.Inf s₂ :=
  proof_inf_first h

/-- **What a finite run shows: the run has a first step of the second kind, or none.**  If the run
is to diverge, no thread of the second kind is at `⊥` after steps of the first kind, and the
steps keep `Φ`. -/
theorem fin_first {Φ : St → Prop} {d : Bool} {s : St}
    (hbot : d = true → ∀ s₁, W.alone.Reach s s₁ → ¬ W.bot₂ s₁)
    (hΦ : d = true → ∀ x y, W.a x y ∨ W.b x y → Φ x → Φ y) (h : W.joined.Fin Φ d s) :
    W.alone.Fin Φ d s ∨ ∃ s₁ s₂, W.alone.Reach s s₁ ∧ W.b s₁ s₂ ∧ W.joined.Fin Φ d s₂ :=
  proof_fin_first hbot hΦ h

end Sys3

end SSA
