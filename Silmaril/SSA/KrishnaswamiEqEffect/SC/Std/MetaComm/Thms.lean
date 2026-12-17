module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.MetaComm

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/MetaComm.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ}
  {Sg : Designated.Ref.Specs (Designated.SC.Std.model 𝔸).toInterpretation}
  {Ax : Designated.Ref.CAx (thr 𝔸)} {l : SSA.Std.sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

theorem arr_eta {μ : Mode} {A : SSA.Std.sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ)) :=
  h.arr_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun _ h => h.2.1 rfl) (fun _ h => h.2.2 rfl)
    CRuleD16.noRoInv_of_isLabFormer

theorem arr_eta_inv {μ : Mode} {A : SSA.Std.sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ))) :
    CDerOn Sg.lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  proof_arr_eta_inv h

end SC.Std

end SSA.Va743ddf4
