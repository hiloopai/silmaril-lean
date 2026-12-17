module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaBeta.lean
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

/-- Contract an arrow β-redex, retaining every predicate of its declared effect. -/
theorem arr_beta {μ : Mode} {A : sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : (eff 𝔸).E Γ, CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P
        ε') ∧
      ((eff 𝔸).fx ε').le ((eff 𝔸).fx ε) :=
  V2cf150ea.Ref.CDerOn.arr_beta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl)
    (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) h

/-- Derive arrow β from the partial typing of the application. -/
theorem arrBeta_left {b : Bool} {A : sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.eqReg b L (.app (.lam r) v) (r.subst₁ v)
        P) :=
  V2cf150ea.Ref.CDerOn.arrBeta_left CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl)
    (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩ h

end SSA.V2cf150ea.SC.Std
