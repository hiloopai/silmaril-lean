module

public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaAx.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaAx.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sigD16} {ξ : Comp Γ} {ζ : Comp Δ}

theorem proof_pt_substS (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
    (σ : Subst Γ Δ) : (pt (𝔸 := 𝔸) l w).substS σ = pt (l.subst σ) (w.subst σ) :=
  Ref.Assn.ext fun δ => by
    show ({(Heap.single ((model 𝔸).val l ((model 𝔸).substEnv σ δ))
        ((model 𝔸).val w ((model 𝔸).substEnv σ δ)))} : Set _) = {Heap.single _ _}
    rw [(model 𝔸).val_subst, (model 𝔸).val_subst]

theorem proof_ptAny_substS (l : Tm sigD16 .pure Γ (.base .loc)) (σ : Subst Γ Δ) :
    (ptAny (𝔸 := 𝔸) l).substS σ = ptAny (l.subst σ) :=
  Ref.Assn.ext fun δ => by
    show {h | ∃ v, h = Heap.single ((model 𝔸).val l ((model 𝔸).substEnv σ δ)) v}
      = {h | ∃ v, h = Heap.single _ v}
    rw [(model 𝔸).val_subst]

theorem proof_entails_substS_star_top {P : CAssn (thr 𝔸) Γ} {X : Ref.Assn (model 𝔸).toInterpretation Γ}
    {X' : Ref.Assn (model 𝔸).toInterpretation Δ} (σ : Subst Γ Δ) (e : X.substS σ = X')
    (h : P.Entails ((liftA (thr 𝔸) X).star .top)) :
    (P.substS σ).Entails ((liftA (thr 𝔸) X').star .top) := by
  subst e
  intro δ w hw
  obtain ⟨p, q, hp, -, hj⟩ := h _ hw
  refine ⟨p, q, ?_, trivial, hj⟩
  rw [← liftA_substS X σ]
  exact hp

theorem proof_ax_frameClosed : CAx.FrameClosed (ax 𝔸) := by
  intro Γ ξ l L r r' P F h
  cases h <;>
    (rule_by_tag SSA.Designated.SC.Std.ax <;> exact Assn.star_entails_star_top ‹_›)

theorem proof_ax_substClosed : CAx.SubstClosed (ax 𝔸) := by
  intro Γ Δ ξ ζ l L r r' P σ h
  cases h
  case commute f g v u e e' r h =>
    simp only [Ref.CTm.subst, Ref.CTm.subst_ren_swap, MSubst.liftC_val, Tm.subst_wk]
    exact .commute f g _ _ (e.subst σ.all) (e'.subst σ.all) _
      (proof_entails_substS_star_top σ.all (by simp only [csubst]) h)
  case flipDiscard r =>
    simp only [Ref.CTm.subst, Ref.CTm.subst_wk]
    exact .flipDiscard _
  case flipSwap r r' =>
    simp only [Ref.CTm.choice_subst]
    exact .flipSwap _ _
  case flipAssoc r₁ r₂ r₃ =>
    simp only [Ref.CTm.choice_subst]
    exact .flipAssoc _ _ _
  case flipCommute g u r =>
    simp only [Ref.CTm.subst, Ref.CTm.subst_ren_swap, MSubst.liftC_val, Tm.subst_wk]
    exact .flipCommute g _ _
  all_goals
    simp only [Ref.CTm.subst, Ref.CTm.subst_wk, Ref.CTm.subst_subst₁, tm_subst_pairD16,
      MSubst.liftC_val, Tm.subst_wk, Tm.subst_lift_z, csubst]
    rule_by_tag SSA.Designated.SC.Std.ax
  all_goals
    exact proof_entails_substS_star_top σ.all ((proof_pt_substS _ _ σ.all).trans
      (congrArg₂ pt (Tm.subst_all_lg ..) (Tm.subst_all_lg ..))) ‹_›

end SC.Std

end SSA.Designated
