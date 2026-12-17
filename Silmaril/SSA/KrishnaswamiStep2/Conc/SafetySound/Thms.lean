module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.SafetySound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.SafetySound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetySound.lean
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
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

/-- **The safety half of soundness, at one step** (safety.md 3.2): the conclusion of a rule that
is not `ro-inv` or `eq-effect`, whose premises have their safety clause, has its safety clause.
Each typing rule is sound by a law or a clause of the relation of its mode. -/
theorem CStep.safeIn (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {X : CJudg T 𝓔 → Prop} {c : CRuleD16}
    (hro : c ≠ .roInv) (hee : c ≠ .eqEffectReg) (hee' : c ≠ .eqEffectLab)
    (hX : ∀ j, X j → j.TySafeIn 𝒮) {j : CJudg T 𝓔} (h : CStep 𝒪 𝓔 Ax X c j) :
    j.TySafeIn 𝒮 :=
  CStep.proof_safeIn 𝒮 hro hee hee' hX h

section On

variable (𝒮 : Specified.Ref.Safety.Moded T 𝒪) {R : Bool → CRuleD16 → Prop} (hRo : ¬ R false .roInv)
  (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab)

include hRo hR hR'

/-- **The safety half of soundness**: a judgement derivable with a set of rules that has no
`ro-inv` and no `eq-effect` has its safety clause in the relation.  The three rules are rules of
typing, so the set is asked to lack them at the flag `false`. -/
theorem CDerOn.safeIn {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) : j.TySafeIn 𝒮 :=
  CDerOn.proof_safeIn 𝒮 hRo hR hR' h

/-- **A typed region is valid in the relation of its mode**, if it is derivable without `ro-inv`
and `eq-effect`. -/
theorem CDerOn.reg_validIn {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : (𝒮.rel μ).ValidReg L r P :=
  CDerOn.safeIn 𝒮 hRo hR hR' h

/-- **A typed label term is valid in the relation of its mode**, at each exit. -/
theorem CDerOn.lab_validIn {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {μ : Mode}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) : (𝒮.rel μ).ValidLab L t M :=
  CDerOn.safeIn 𝒮 hRo hR hR' h

end On

end Ref

end SSA.Vff77e904
