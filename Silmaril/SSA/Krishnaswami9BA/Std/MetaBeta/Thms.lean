module

public import Silmaril.SSA.KrishnaswamiDec16.Std.MetaBeta.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.Krishnaswami9BA.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/MetaBeta.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {Sg : Ref.SpecsD16 (modelD16 𝔸)}
  {Ax : Ref.CAx9BA (thrD16 𝔸)} {l : sigD16.LTy} {L : Ref.LTyRD16 (thrD16 𝔸).parts Γ l}

/-- **(S7), ⇒-β at the standard model**: `Γ | k : L ⊢ (λx. r) v : P ! ε`, derived without `ro-inv` and
`eq-effect`, gives `Γ | k : L ⊢ r[v/x] : P ! ε'` for an effect `ε'` with every predicate of `ε`. -/
theorem arr_beta9BA {μ : Mode} {A : sigD16.Ty} {r : CTm9BA (thrD16 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA Sg (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : (eff9BA 𝔸).E Γ, CDerOn9BA Sg (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P ε') ∧
      ((eff9BA 𝔸).fx ε').le ((eff9BA 𝔸).fx ε) :=
  h.arr_beta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)

/-- The rule ⇒-β at the standard model, with the typing of the left side only. -/
theorem arrBeta_left9BA {b : Bool} {A : sigD16.Ty} {r : CTm9BA (thrD16 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssnD16 (thrD16 𝔸) Γ} {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA Sg (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn9BA Sg (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.eqReg b L (.app (.lam r) v) (r.subst₁ v) P) :=
  h.arrBeta_left CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩

end Std

end SSA
