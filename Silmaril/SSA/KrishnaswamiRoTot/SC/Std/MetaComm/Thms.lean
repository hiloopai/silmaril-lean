module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaGen.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/MetaComm.lean` at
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

theorem arr_eta {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.lab μ L t (.arr A P φ)) :=
  h.arr_eta CRule.noRoInv_of_isGen CRule.noRo_noRoInv (fun _ h => h.2.2.1 rfl) (fun _ h => h.2.2.2 rfl)
    CRule.noRoInv_of_isLabFormer

theorem arr_eta_inv {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv) (.lab μ L t (.arr A P φ))) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRule.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  h.arr_eta_inv CRule.noRoInv_of_isGen (fun _ h => h.2.2.1 rfl) (fun _ h => h.2.2.2 rfl)
    ⟨by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide, by decide⟩ φ
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩

end SSA.V029ee33c.SC.Std
