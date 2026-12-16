module

public import Silmaril.SSA.KrishnaswamiValidity.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaComm.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Ref.CAx (thr 𝔸)} {l : sigD16.LTy} {L : Ref.LTyR (thr 𝔸).parts Γ l}

/-- **(S7), ⇒-η from left to right, at the standard model.** -/
theorem arr_eta {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ)) :=
  h.arr_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    CRuleD16.noRoInv_of_isLabFormer

/-- **(S7), ⇒-η from right to left, at the standard model.** -/
theorem arr_eta_inv {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ))) :
    CDerOn Sg (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  h.arr_eta_inv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ φ
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩

end SC.Std

end SSA.Designated
