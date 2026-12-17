module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaRen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.MetaRen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaRen.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ Δ : Ctx S} {ξ : Comp Γ} {ζ : Comp Δ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

/-- A renaming of a judgement is a substitution. -/
theorem CJudg.subst_ofRen : (j : CJudg T 𝓔) → {Δ : Ctx S} → {ζ : Comp Δ} →
    (ρ : MRen j.mark ζ) → j.subst (MSubst.ofRen ρ) = j.ren ρ :=
  CJudg.proof_subst_ofRen

/-- Weakening of a judgement is the renaming that weakens. -/
theorem CJudg.wk_eq_ren (A : S.Ty) : (j : CJudg T 𝓔) →
    j.wk A = j.ren (ζ := j.mark.c (A := A)) MRen.wkC :=
  CJudg.proof_wk_eq_ren A

section On

variable {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
  (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
  (hlaw : ∀ b, R b .law → CLaw.SubstClosed 𝓔 Ax)

include hq hq' hlaw

/-- **(S2)**, for a set of rules that has the two rules `conseq`: a judgement derivable with the
rules is derivable with them after a renaming of its value variables. -/
theorem CDerOn.ren {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) {Δ : Ctx S} {ζ : Comp Δ}
    (ρ : MRen j.mark ζ) :
    CDerOn 𝒪 𝓔 Ax R (j.ren ρ) := by
  rw [← CJudg.subst_ofRen]
  exact h.subst hq hq' hlaw _

/-- **(S2) Weakening** by one variable, for a set of rules that has the two rules `conseq`. -/
theorem CDerOn.wk {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) (A : S.Ty) :
    CDerOn 𝒪 𝓔 Ax R (j.wk A) := by
  rw [CJudg.wk_eq_ren]
  exact h.ren hq hq' hlaw _

/-- (S2) Weakening by one variable, for a region. -/
theorem CDerOn.wk_reg {μ : Mode} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (A : S.Ty) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ (L.wk (A := A)) r.wk P.wk (𝓔.wk ε)) :=
  h.wk hq hq' hlaw A

end On

end Ref

end SSA.Vff77e904
