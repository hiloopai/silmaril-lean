module

public import Silmaril.SSA.KrishnaswamiProtocols.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/AssnLaws.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Rules

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Sg : Ref.SpecsD16 I} {𝓔 : Ref.Graded.CEffAlg T}
  {Ax : Ref.CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : Ref.LTyRD16 T.parts Γ l}

open Ref

set_option hygiene false in
/-- A rule that a set with every rule but `eq-effect`, `det` and `fix-unif` has, where `hR` says
that. -/
local macro "ok" : term => `(hR _ (by decide))

variable {R : Bool → CRuleD16 → Prop}

theorem Graded.CDerOn.proof_joinObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {Q : FmlInD16 T Γ}
    {F : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm9BA T Γ ξ l .reg} {m : WithTop ℕ}
    {O : Finset ℕ} {ε : 𝓔.E Γ} (hb : Below Q.lv m O)
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r (((Ref.obsAD16 T Γ m O).star Q.assn).star F) ε)) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.join v r) (((Ref.obsAD16 T Γ m O).star (handleD16 v.lg Q)).star F)
      (𝓔.seq (𝓔.joinT v.lg) ε)) := by
  cases μ with
  | tot => exact Graded.CDerOn.joinTotal ok hb h
  | part =>
    refine Graded.CDerOn.conseq ok .part (Graded.CDerOn.join ok (Q := Q) (F := (Ref.obsAD16 T Γ m O).star F)
      (Graded.CDerOn.conseq ok .part h (entails_of_eqD16 ?_))) (entails_of_eqD16 ?_)
    · ac_rfl
    · ac_rfl

theorem Graded.CDerOn.proof_forkObs (hR : ∀ c, c.NoDet → R false c) (μ : Mode) {P Q : FmlInD16 T Γ}
    {F Φ : CAssnD16 T Γ} {φ : Fx} {c : CTm9BA T Γ ξ (.arr .unit) .reg}
    {r : CTm9BA T (.base T.tid :: Γ) ξ.c l .reg} {εc ε : 𝓔.E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ))
    (hP' : ∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p)
    (hc : Graded.CDerOn Sg 𝓔 Ax R
      (.reg μ (.arr .unit ((Ref.obsAD16 T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (((Ref.obsAD16 T Γ Q.lv ∅).star P.assn).and Φ) εc))
    (hr : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L.wk r ((handleD16 (.var .z) Q.wk).star F.wk) (𝓔.wk ε))) :
    Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε))) := by
  cases μ with
  | tot => exact Graded.CDerOn.forkTotal ok hΦ hent hP hP' hc hr
  | part =>
    refine Graded.CDerOn.fork ok hΦ hent hP
      (Graded.CDerOn.narrowReg ok .part hc (SubDD16.arr ?_ (Fx.le_refl φ))) hr
    exact star_monoD16 (fun _ q hq => ⟨hq.1, by rw [hq.2]; exact Obs.noConfusion⟩)
      (entails_reflD16 _)

end Rules

end Std

end SSA
