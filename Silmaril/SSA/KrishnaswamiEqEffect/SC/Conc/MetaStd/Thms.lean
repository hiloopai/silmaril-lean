module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaStd.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/MetaStd.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Va743ddf4.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}
  {Sg : Designated.Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Designated.Ref.CAx (thr 𝔸)}
  {l : SSA.Std.sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

theorem cder_spawn (hlaw : Vff77e904.Ref.CLaw.SubstClosed (Vff77e904.SC.Std.eff 𝔸) Ax) (μ : Mode) (n : ℕ)
    {P : FmlIn (thr 𝔸) Γ} {F Φ : CAssn (thr 𝔸) Γ} {φ : Fx}
    {c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg} {r : CTm (thr 𝔸) Γ ξ l .reg} {εc ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (hΦ : Φ.IsPure) (hent : (P.assn.star F).Entails Φ)
    (hP : ∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise (thr 𝔸).sem (P.at γ))
    (hP' : μ = .tot → ∀ γ, ((P.assn.star F).sat γ).Nonempty →
      ∀ p ∈ (thr 𝔸).sem (P.at γ), NoHeld p)
    (hc : CDer Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (.reg μ (.arr .unit (Designated.Ref.obsA (thr 𝔸) (.unit :: Γ) n ∅) φ) c
      (((Designated.Ref.obsA (thr 𝔸) Γ n ∅).star P.assn).and Φ) εc))
    (hr : CDer Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (.reg μ L r F ε)) :
    CDer Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (.reg μ L (.spawn P (BodyIn.emp.fml n) c r) (P.assn.star F)
      ((Vff77e904.SC.Std.eff 𝔸).seq (Vff77e904.SC.Std.eff 𝔸).fork ((Vff77e904.SC.Std.eff 𝔸).par εc ((Vff77e904.SC.Std.eff 𝔸).seq (Vff77e904.SC.Std.eff 𝔸).detachAny ε)))) :=
  CDer.spawn hlaw μ hΦ hent hP hP' (fun _ => rfl) hc hr

end SC.Std

end SSA.Va743ddf4
