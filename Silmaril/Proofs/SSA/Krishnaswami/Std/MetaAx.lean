module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaAx.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sig}

theorem proof_pt_substS (l : Tm sig .pure Γ (.base .loc)) (w : Tm sig .pure Γ (.base .val))
    (σ : Subst Γ Δ) : (pt (𝔸 := 𝔸) l w).substS σ = pt (l.subst σ) (w.subst σ) :=
  Assn.ext fun δ => by
    show {h | h = Heap.single ((model 𝔸).val l ((model 𝔸).substEnv σ δ))
      ((model 𝔸).val w ((model 𝔸).substEnv σ δ))} = {h | h = Heap.single _ _}
    rw [(model 𝔸).val_subst, (model 𝔸).val_subst]

theorem proof_ptAny_substS (l : Tm sig .pure Γ (.base .loc)) (σ : Subst Γ Δ) :
    (ptAny (𝔸 := 𝔸) l).substS σ = ptAny (l.subst σ) :=
  Assn.ext fun δ => by
    show {h | ∃ v, h = Heap.single ((model 𝔸).val l ((model 𝔸).substEnv σ δ)) v}
      = {h | ∃ v, h = Heap.single _ v}
    rw [(model 𝔸).val_subst]

theorem proof_tm_subst_pair {A B : sig.Ty} (v : Tm sig .pure Γ A) (w : Tm sig .pure Γ B)
    (σ : Subst Γ Δ) : (Tm.pair v w).subst σ = .pair (v.subst σ) (w.subst σ) := by
  simp only [Tm.subst]

theorem proof_entails_substS_star_top {P : CAssn (thr 𝔸) Γ} {X : Ref.Assn (model 𝔸) Γ}
    {X' : Ref.Assn (model 𝔸) Δ} (σ : Subst Γ Δ) (e : X.substS σ = X')
    (h : P.Entails ((liftA (thr 𝔸) X).star .top)) :
    (P.substS σ).Entails ((liftA (thr 𝔸) X').star .top) := by
  subst e
  intro δ w hw
  obtain ⟨p, q, hp, -, hj⟩ := h _ hw
  refine ⟨p, q, ?_, trivial, hj⟩
  rw [← liftA_substS X σ]
  exact hp

theorem proof_ax_frameClosed : CAx.FrameClosed (ax 𝔸) := by
  intro Γ l L r r' P F h
  cases h <;>
    (rule_by_tag SSA.Std.ax <;> exact Assn.star_entails_star_top ‹_›)

theorem proof_ax_substClosed : CAx.SubstClosed (ax 𝔸) := by
  intro Γ Δ l L r r' P σ h
  cases h
  case commute f g v u e e' r h =>
    simp only [CTm.subst, CTm.subst_ren_swap, Tm.subst_wk]
    exact .commute f g _ _ (e.subst σ) (e'.subst σ) _
      (proof_entails_substS_star_top σ (by simp only [csubst]) h)
  all_goals
    simp only [CTm.subst, CTm.subst_wk, CTm.subst_subst₁, CTm.subst_havoc, proof_tm_subst_pair,
      Tm.subst_wk, Tm.subst_lift_z, csubst, proof_pt_substS, proof_ptAny_substS]
    rule_by_tag SSA.Std.ax
  all_goals exact proof_entails_substS_star_top σ (proof_pt_substS _ _ σ) ‹_›

end Std

end SSA
