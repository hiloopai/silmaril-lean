module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaComm.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Std.MetaBeta.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaComm.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std (sigD16)
open _root_.SSA.Designated.SC.Std

open _root_.SSA.Specified.Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Designated.Ref.Specs (model 𝔸).toInterpretation}
  {Ax : Designated.Ref.CAx (thr 𝔸)} {l : sigD16.LTy} {L : Designated.Ref.LTyR (thr 𝔸).parts Γ l}

/-- **(S7), ⇒-η from left to right, at the standard model.** -/
theorem arr_eta {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ))) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ)) :=
  h.arr_eta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    CRuleD16.noRoInv_of_isLabFormer

/-- **(S7), ⇒-η from right to left, at the standard model.** -/
theorem arr_eta_inv {μ : Mode} {A : sigD16.Ty} {t : CTm (thr 𝔸) Γ ξ l (.lab (.arr A))}
    {P : CAssn (thr 𝔸) (A :: Γ)} {φ : Fx}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.lab μ L t (.arr A P φ))) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv)
      (.lab μ L (.lam (.app t.wk (.var .z))) (.arr A P φ)) :=
  h.arr_eta_inv CRuleD16.noRoInv_of_isGen (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)
    ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ φ
    ⟨fun h => h, fun h => h, fun h => h⟩ ⟨fun h => h, fun h => h, fun h => h⟩

end SC.Std

end SSA.Specified
