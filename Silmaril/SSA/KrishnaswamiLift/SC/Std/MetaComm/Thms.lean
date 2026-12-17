module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaComm.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16)
open SSA.Ref (CRuleD16)
open SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Specs (model 𝔸).toInterpretation}
  {Ax : CAx (thr 𝔸)} {l : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ l}

/-- Contract an arrow η-expansion at the same label type. -/
theorem arr_eta {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ)) :=
  V2cf150ea.Ref.CDerOn.arr_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl)
    (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) CRuleD16.noRoInv_of_isLabFormer h

/-- Expand a label of arrow type at the same type. -/
theorem arr_eta_inv {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ))) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  V2cf150ea.Ref.CDerOn.arr_eta_inv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ φ
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩ h

end SSA.V2cf150ea.SC.Std
