module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Assn.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Sg : Ref.SpecsD16 I} {𝓔 : Ref.CEffAlg9BA T}
  {Ax : Ref.CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Ref.LTyRD16 T.parts Γ l}

open Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

theorem CDerOn9BA.proof_joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : CDerOn9BA Sg 𝓔 Ax R (.reg μ L r (((Ref.obsAD16 T Γ m O).star Q.assn).star F) ε)) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsAD16 T Γ m O).star (handleD16 v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) := by
  cases μ with
  | tot => exact CDerOn9BA.joinTotal ok hb h
  | part =>
    refine CDerOn9BA.conseq ok .part (CDerOn9BA.join ok (Q := Q) (F := (Ref.obsAD16 T Γ m O).star F)
      (CDerOn9BA.conseq ok .part h (entails_of_eqD16 ?_))) (entails_of_eqD16 ?_)
    · ac_rfl
    · ac_rfl

theorem CDerOn9BA.proof_forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlInD16 T Γ}
    {F Φ : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : CDerOn9BA Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Ref.obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : CDerOn9BA Sg 𝓔 Ax R (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    CDerOn9BA Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact CDerOn9BA.forkTotal ok hΦ hent hP hP' hc hr
  | part =>
    refine CDerOn9BA.fork ok hΦ hent hP
      (CDerOn9BA.narrowReg ok .part hc (SubDD16.arr ?_ (Fx.le_refl φ))) hr
    exact star_monoD16 (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (entails_reflD16 _)

end Rules

end Std

end SSA
