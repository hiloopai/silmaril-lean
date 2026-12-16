module

public import Silmaril.SSA.Krishnaswami9BA.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaComm.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Ref.SpecsD16 (modelD16 𝔸)}
  {Ax : Ref.CAx9BA (thrD16 𝔸)} {l : sigD16.LTy} {L : Ref.LTyRD16 (thrD16 𝔸).parts Γ l}

/-- **(S7), ⇒-η from left to right, at the standard model.** -/
theorem Graded.arr_eta {μ : Mode} {A : sigD16.Ty} {t : CTm9BA (thrD16 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssnD16 (thrD16 𝔸) (A :: Γ)} {φ : Fx}
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ)) :=
  h.arr_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    CRuleD16.noRoInv_of_isLabFormer

/-- **(S7), ⇒-η from right to left, at the standard model.** -/
theorem Graded.arr_eta_inv {μ : Mode} {A : sigD16.Ty} {t : CTm9BA (thrD16 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssnD16 (thrD16 𝔸) (A :: Γ)} {φ : Fx}
    (h : Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ))) :
    Graded.CDerOn Sg (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  h.arr_eta_inv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ φ
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩

end Std

end SSA
