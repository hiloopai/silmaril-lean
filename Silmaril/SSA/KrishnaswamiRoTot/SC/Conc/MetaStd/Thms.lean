module

public import Silmaril.SSA.KrishnaswamiLift.SC.Conc.MetaStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.Rules.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Conc/MetaStd.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Designated.Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Designated.Ref.CAx (thr 𝔸)}
  {l : sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

theorem cder_spawn (hlaw : Vff77e904.Ref.CLaw.SubstClosed (eff 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlIn (thr 𝔸) Γ} {F Φ : CAssn (thr 𝔸) Γ} {φ : Fx}
    {c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg} {r : CTm (thr 𝔸) Γ ξ l .reg} {εc ε : (eff 𝔸).E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise (thr 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty →
      ∀ p ∈ (thr 𝔸).sem (P.at γ), NoHeld p)
    (hc : CDer Sg.lift (eff 𝔸) Ax (.reg μ (.arr .unit (Designated.Ref.obsA (thr 𝔸) (.unit :: Γ) n ∅) φ) c
      (((Designated.Ref.obsA (thr 𝔸) Γ n ∅).star P.assn).and Φ) εc))
    (hr : CDer Sg.lift (eff 𝔸) Ax (.reg μ L r F ε)) :
    CDer Sg.lift (eff 𝔸) Ax (.reg μ L (.spawn P (BodyIn.emp.fml n) c r) (P.assn.star F)
      ((eff 𝔸).seq (eff 𝔸).fork ((eff 𝔸).par εc ((eff 𝔸).seq (eff 𝔸).detachAny ε)))) :=
  CDer.spawn hlaw μ hΦ hent hP hP' (fun _ => rfl) hc hr

end SSA.V029ee33c.SC.Std
