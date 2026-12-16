module

public import Silmaril.SSA.KrishnaswamiRevised.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaComm.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {Sg : Ref.SpecsD16 (modelD16 𝔸)}
  {Ax : Ref.CAxD16 (thrD16 𝔸)} {l : sigD16.LTy} {L : Ref.LTyRD16 (thrD16 𝔸).parts Γ l}

/-- **(S7), ⇒-η from left to right, at the standard model.** -/
theorem arr_etaD16 {μ : Mode} {A : sigD16.Ty} {t : CTmD16 (thrD16 𝔸) Γ l (.lab (.arr A))}
    {P : CAssnD16 (thrD16 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ)) :=
  h.arr_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    CRuleD16.noRoInv_of_isLabFormer

/-- **(S7), ⇒-η from right to left, at the standard model.** -/
theorem arr_eta_invD16 {μ : Mode} {A : sigD16.Ty} {t : CTmD16 (thrD16 𝔸) Γ l (.lab (.arr A))}
    {P : CAssnD16 (thrD16 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ))) :
    CDerOnD16 Sg (effD16 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  h.arr_eta_inv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (SFx.run φ)
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩

end Std

end SSA
