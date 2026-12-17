module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/MetaBeta.lean` at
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
  {Ax : Designated.Ref.CAx (thr 𝔸)} {l : sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

theorem arr_beta {μ : Mode} {A : sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : (eff 𝔸).E Γ, CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.reg μ L (r.subst₁ v) P
        ε') ∧
      ((eff 𝔸).fx ε').le ((eff 𝔸).fx ε) :=
  h.arr_beta CRule.noRoInv_of_isGen CRule.noRo_noRoInv (fun _ h => h.2.2.1 rfl) (fun _ h => h.2.2.2 rfl)

theorem arrBeta_left {b : Bool} {A : sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.eqReg b L (.app (.lam r) v) (r.subst₁ v)
        P) :=
  h.arrBeta_left CRule.noRoInv_of_isGen CRule.noRo_noRoInv (fun _ h => h.2.2.1 rfl)
    (fun _ h => h.2.2.2 rfl) ⟨by decide, by decide, by decide, by decide⟩

end SSA.V029ee33c.SC.Std
