module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaStd.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Std.Fml.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/MetaStd.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Ref.CAx (thr 𝔸)}
  {l : sigD16.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

open Ref

/-- **(S14), `spawn`**, in the standard model.  The formula for `emp` has the level `n`. -/
theorem cder_spawn (hlaw : CLaw.SubstClosed (eff 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlIn (thr 𝔸) Γ} {F Φ : CAssn (thr 𝔸) Γ} {φ : Fx}
    {c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg} {r : CTm (thr 𝔸) Γ ξ l .reg} {εc ε : (eff 𝔸).E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise (thr 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty →
      ∀ p ∈ (thr 𝔸).sem (P.at γ), NoHeld p)
    (hc : CDer Sg (eff 𝔸) Ax (.reg μ (.arr .unit (Ref.obsA (thr 𝔸) (.unit :: Γ) n ∅) φ) c
      (((Ref.obsA (thr 𝔸) Γ n ∅).star P.assn).and Φ) εc))
    (hr : CDer Sg (eff 𝔸) Ax (.reg μ L r F ε)) :
    CDer Sg (eff 𝔸) Ax (.reg μ L (.spawn P (BodyIn.emp.fml n) c r) (P.assn.star F)
      ((eff 𝔸).seq (eff 𝔸).fork ((eff 𝔸).par εc ((eff 𝔸).seq (eff 𝔸).detachAny ε)))) :=
  CDer.spawn hlaw μ hΦ hent hP hP' (fun _ => rfl) hc hr

end SC.Std

end SSA.Interpreted
