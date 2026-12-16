module

public import Silmaril.SSA.BasePreservation.Parameters.Defs
import Silmaril.Proofs.SSA.BasePreservation.Parameters.Last

/-!
# Unrestricted weakening with parameterized replacement

New proofs and a proposed change to one rule of Neel Krishnaswami's *ssa-v2*.
See `docs/projects/compilers/ssa-v2/comparisons/base-parameters.md`.
-/

public section

namespace SSA.BasePreservation.Parameters

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ Θ : Ctx sig}
  {p : Code N Γ} {j : Site.J N} {b : Rule}

/-- Both behaviors agree under any caller frame and continuation. -/
theorem Call.agree (a : Call p Δ) (h : p.typing.Valid) :
    AgreeReg (.slet (.lam a.r) (p.c.subst a.args))
      (statement (p.P.substS a.args) (p.Q.substS a.args.lift.lift) a.r) ((p.P.substS a.args).star a.F) :=
  Proofs.agree a h

theorem Call.equation_subst (a : Call p Δ) (σ : Subst Δ Θ) (d e : Fx) :
    BaseStructure.subst (heapSubst N) (a.site d e).equation σ = ((a.subst σ).site d e).equation :=
  Proofs.equation_subst a σ d e

/-- When a heap certificate is available, the inference is already admissible
in the pinned calculus with the same caller. -/
theorem Call.base_of_producer (a : Call p Δ) {d e : Fx} (h : Producer p.Q p.c p.P)
    (hl : Proven (a.site d e).left) (hr : Proven (a.site d e).right) :
    Proven (a.site d e).equation :=
  Proofs.base_of_producer a h hl hr

/-- Another pinned derivation uses the ordinary transported producer typing
when the two fresh exits coincide. -/
theorem Call.base_of_avoids (a : Call p Δ) {d e : Fx} (h : ¬ Collision p.Q a.args)
    (hc : Proven (BaseStructure.subst (heapSubst N) p.typing a.args))
    (hl : Proven (a.site d e).left) (hr : Proven (a.site d e).right) :
    Proven (a.site d e).equation :=
  Proofs.base_of_avoids a h hc hl hr

/-- All 123 original rules are admissible in the proposed system. -/
theorem Checked.inference (hs : Step (specs N) (HeapTypicality.effects N) Checked b j) : Checked j :=
  Proofs.inference hs

theorem Checked.of_base (h : Proven j) : Checked j :=
  Proofs.embed h

/-- Semantic soundness with the original heap machine, including arbitrary nesting. -/
theorem Checked.sound (h : Checked j) : j.Valid :=
  Proofs.sound h

/-- Includes every judgment, mode, grade and rule, without a support restriction. -/
theorem Checked.substitute (h : Checked j) (σ : Subst (ctx j) Δ) :
    Checked (subst (heapSubst N) j σ) :=
  Proofs.substitute h σ

theorem Checked.weaken (h : Checked j) (A : sig.Ty) : Checked (wk A j) :=
  wk_subst j A ▸ h.substitute (Subst.ofRen (Ren.wk (A := A)))

/-- The final inference can still be replacement after changing the value context. -/
theorem last_subst (hs : Step (specs N) (HeapTypicality.effects N) Proven .replace j)
    (σ : Subst (ctx j) Δ) : Nonempty (Last N (subst (heapSubst N) j σ)) :=
  Proofs.last_subst hs σ

theorem Last.checked (h : Last N j) : Checked j :=
  h.conclusion ▸ Checked.applyCode h.call h.δ h.δ' (Checked.of_base h.producer) h.left h.right

/-- A concrete difference between the two final inference rules.
The original system can still derive this equation by other means. -/
theorem ghost_last :
    let j := wk Addr (ghostEquation N)
    Nonempty (Last N j) ∧ ¬ Step (specs N) (HeapTypicality.effects N) Proven .replace j :=
  ⟨wk_subst (ghostEquation N) Addr ▸ last_subst (ghost_last_replace N) (Subst.ofRen (Ren.wk (A := Addr))),
    ghost_no_last_replace N⟩

end SSA.BasePreservation.Parameters
