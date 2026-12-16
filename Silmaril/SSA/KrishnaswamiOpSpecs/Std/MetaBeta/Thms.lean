module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaLawLeft.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/MetaBeta.lean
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

/-- **(S7), ⇒-β at the standard model**: `Γ | k : L ⊢ (λx. r) v : P ! ε`, derived without `ro-inv` and
`eq-effect`, gives `Γ | k : L ⊢ r[v/x] : P ! ε'` for an effect `ε'` with every predicate of `ε`. -/
theorem arr_beta {μ : Mode} {A : sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (.app (.lam r) v) P ε)) :
    ∃ ε' : (eff 𝔸).E Γ, CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg μ L (r.subst₁ v) P
        ε') ∧
      ((eff 𝔸).fx ε').le ((eff 𝔸).fx ε) :=
  h.arr_beta CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)

/-- The rule ⇒-β at the standard model, with the typing of the left side only. -/
theorem arrBeta_left {b : Bool} {A : sigD16.Ty} {r : CTm (thr 𝔸) (A :: Γ) ξ.c l .reg}
    {v : Tm sigD16 .pure ξ.ctx A} {P : CAssn (thr 𝔸) Γ} {ε : (eff 𝔸).E Γ}
    (h : CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.reg .part L (.app (.lam r) v) P ε)) :
    CDerOn Sg.lift (eff 𝔸) Ax (fun _ => CRuleD16.NoRoInv) (.eqReg b L (.app (.lam r) v) (r.subst₁ v)
        P) :=
  h.arrBeta_left CRuleD16.noRoInv_of_isGen (fun h => h.1 rfl) (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl) ⟨by decide, by decide, by decide⟩

end SC.Std

end SSA.Specified
