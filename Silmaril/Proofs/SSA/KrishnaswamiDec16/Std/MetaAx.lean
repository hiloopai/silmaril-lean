module

public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaAx.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaThen.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaAx.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ Δ : Ctx sigD16}

theorem proof_pt_substSD16 (l : Tm sigD16 .pure Γ (.base .loc)) (w : Tm sigD16 .pure Γ (.base .val))
    (σ : Subst Γ Δ) : (ptD16 (𝔸 := 𝔸) l w).substS σ = ptD16 (l.subst σ) (w.subst σ) :=
  AssnD16.ext fun δ => by
    show ({(Heap.single ((modelD16 𝔸).val l ((modelD16 𝔸).substEnv σ δ))
      ((modelD16 𝔸).val w ((modelD16 𝔸).substEnv σ δ)))} : Set _) = {Heap.single _ _}
    rw [(modelD16 𝔸).val_subst, (modelD16 𝔸).val_subst]

theorem proof_ptAny_substSD16 (l : Tm sigD16 .pure Γ (.base .loc)) (σ : Subst Γ Δ) :
    (ptAnyD16 (𝔸 := 𝔸) l).substS σ = ptAnyD16 (l.subst σ) :=
  AssnD16.ext fun δ => by
    show {h | ∃ v, h = Heap.single ((modelD16 𝔸).val l ((modelD16 𝔸).substEnv σ δ)) v}
      = {h | ∃ v, h = Heap.single _ v}
    rw [(modelD16 𝔸).val_subst]

theorem proof_tm_subst_pairD16 {A B : sigD16.Ty} (v : Tm sigD16 .pure Γ A) (w : Tm sigD16 .pure Γ B)
    (σ : Subst Γ Δ) : (Tm.pair v w).subst σ = .pair (v.subst σ) (w.subst σ) := by
  simp only [Tm.subst]

theorem proof_entails_substS_star_topD16 {P : CAssnD16 (thrD16 𝔸) Γ} {X : Ref.AssnD16 (modelD16 𝔸) Γ}
    {X' : Ref.AssnD16 (modelD16 𝔸) Δ} (σ : Subst Γ Δ) (e : X.substS σ = X')
    (h : P.Entails ((liftAD16 (thrD16 𝔸) X).star .top)) :
    (P.substS σ).Entails ((liftAD16 (thrD16 𝔸) X').star .top) := by
  subst e
  intro δ w hw
  obtain ⟨p, q, hp, -, hj⟩ := h _ hw
  refine ⟨p, q, ?_, trivial, hj⟩
  rw [← liftA_substSD16 X σ]
  exact hp

theorem proof_ax_frameClosedD16 : CAxD16.FrameClosed (axD16 𝔸) := by
  intro Γ l L r r' P F h
  cases h <;>
    (rule_by_tag SSA.Std.axD16 <;> exact AssnD16.star_entails_star_top ‹_›)

theorem proof_ax_substClosedD16 : CAxD16.SubstClosed (axD16 𝔸) := by
  intro Γ Δ l L r r' P σ h
  cases h with
  | commute f g v u e e' r h =>
    simp only [CTmD16.subst, CTmD16.subst_ren_swap, Tm.subst_wk]
    exact .commute f g _ _ (e.subst σ) (e'.subst σ) _
      (proof_entails_substS_star_topD16 σ (by simp only [csubst]) h)
  | flipDiscard r =>
    simp only [CTmD16.subst, CTmD16.subst_wk]
    exact .flipDiscard _
  | flipSwap r r' =>
    simp only [CTmD16.choice_subst]
    exact .flipSwap _ _
  | flipAssoc r₁ r₂ r₃ =>
    simp only [CTmD16.choice_subst]
    exact .flipAssoc _ _ _
  | flipCommute g u r =>
    simp only [CTmD16.subst, CTmD16.subst_ren_swap, Tm.subst_wk]
    exact .flipCommute g _ _
  | read | writeSame =>
    simp only [CTmD16.subst, CTmD16.subst_wk, CTmD16.subst_subst₁, proof_tm_subst_pairD16,
      csubst]
    rule_by_tag SSA.Std.axD16
    exact proof_entails_substS_star_topD16 σ (proof_pt_substSD16 _ _ σ) ‹_›
  | _ =>
    simp only [CTmD16.subst, CTmD16.subst_wk, proof_tm_subst_pairD16,
      Tm.subst_wk, Tm.subst_lift_z, csubst]
    rule_by_tag SSA.Std.axD16

end Std

end SSA
