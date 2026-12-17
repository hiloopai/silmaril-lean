module

import Silmaril.SSA.KrishnaswamiLift.Generic.Thms

/-!
Clients of Neel Krishnaswami's generic concurrent calculus at
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. No particular heap,
interpretation of the actions or semantic soundness premise is used.
-/

namespace SSA.V2cf150ea.Ref.Client

open Designated Designated.Ref
open scoped ProdAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes}
  {𝒩 : S.ThrDes} {W : Type} [NomSepAlg 𝔸 W] {I : Interpretation 𝔸 𝒟 W}
  {T : ThrModel I 𝒩} {𝒪 : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T}
  {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {P : CAssn T Γ} {b : Bool}

/-- Plug under a branch binder. The untouched branch has a partial
typing in the current rules. Its rule set may enable read-only. -/
theorem replaceLeft (closed : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
    {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B))
    {x y : CTm T (A :: Γ) ξ.c l .reg} {z : CTm T (B :: Γ) ξ.c l .reg}
    {ε : 𝓔.E (B :: Γ)}
    (he : CEq 𝒪 𝓔 Ax b (.reg L.wk x y (P.wk.and (Assn.inlTop v.lg))))
    (hz : CDerOn 𝒪 𝓔 Ax R (.reg .part L.wk z (P.wk.and (Assn.inrTop v.lg)) ε)) :
    CEq 𝒪 𝓔 Ax b (.reg L (.case v x z) (.case v y z) P) :=
  CCtxDer.cong_cDer closed he (CCtxDer.caseL .hole hz)

/-- Convert the entire context in both directions when read-only is
disabled for typings. The equation rules may still be arbitrary. -/
theorem contexts (off : ¬ R false .roInv) (j : CCtxJ T Γ ξ l) :
    CCtxDer 𝒪 𝓔 Ax R L P j ↔ Vff77e904.Ref.CCtxDer 𝒪 𝓔 Ax R L P j :=
  ⟨CCtxDer.toPrevious, CCtxDer.ofPrevious off⟩

/-- The generation equivalence needs no restriction on the rules.
Use a block with old constructors and current derivations at its leaves. -/
theorem assemble (structural : ∀ c, c.isGen = true → R false c)
    {j : CJudg T 𝓔} (g : Vff77e904.Ref.CJudg.Gen 𝒪 Ax R (CDerOn 𝒪 𝓔 Ax R) j) :
    CDerOn 𝒪 𝓔 Ax R j :=
  CJudg.Gen.toOn structural (CJudg.Gen.iff_previous.mpr g)

/-- The largest rule set in the source generation theorem excludes
both effect-transfer rules as well as read-only. -/
theorem letReduction {A : S.Ty} {v : Tm S .pure ξ.ctx A} {r : CTm T (A :: Γ) ξ.c l .reg}
    {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax (fun _ => CRuleD16.NoRoInv) (.reg .part L (.let_ v r) P ε)) :
    CEq 𝒪 𝓔 Ax b (.reg L (.let_ v r) (r.subst₁ v) P) ∧
      Vff77e904.Ref.CEq 𝒪 𝓔 Ax b (.reg L (.let_ v r) (r.subst₁ v) P) := by
  have e := h.letBeta_left (b := b) CRuleD16.noRoInv_of_isGen CRuleD16.not_noRoInv
    (fun x => x.2.1 rfl) (fun x => x.2.2 rfl) ⟨by decide, by decide, by decide⟩
  exact ⟨e.toCDer, CDer.toPrevious e.toCDer⟩

/-- For several compatible steps the intermediate effects can change.
The effect predicates at the final term still include the original ones. -/
theorem reduceMany {μ ν : Mode} (structural : ∀ c, c.isGen = true → R false c)
    (ro : ¬ R false .roInv) (reg : ¬ R false .eqEffectReg) (lab : ¬ R false .eqEffectLab)
    (part : CRuleD16.HasPart R) {Rel : CTmRel T} (closed : Rel.SubstClosed)
    (one : ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν Rel j)
    {r s : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε))
    (below : Mode.Below ν μ) (steps : CTm.Steps Rel r s) :
    CEq 𝒪 𝓔 Ax b (.reg L r s P) ∧
      ∃ δ, CDerOn 𝒪 𝓔 Ax R (.reg ν L s P δ) ∧ (𝓔.fx δ).le (𝓔.fx ε) :=
  h.follows_steps_reg structural ro reg lab part closed one below steps

end SSA.V2cf150ea.Ref.Client
