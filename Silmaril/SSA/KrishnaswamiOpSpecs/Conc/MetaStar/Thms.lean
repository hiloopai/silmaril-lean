module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MetaRen.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.AssnLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.MetaStar

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStar.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

namespace Assn

/-- (E7), for a premise with a rest of two parts and a pure hypothesis. -/
theorem _root_.SSA.Designated.Ref.Assn.pure_assoc {P F G Φ : Assn I Γ} (hΦ : Φ.IsPure) :
    ((P.star (F.star G)).and Φ).Entails (((P.star F).and Φ).star G) :=
  Designated.Ref.entails_of_eq (by rw [← Designated.Ref.star_assoc, Designated.Ref.Assn.and_pure_star_eq hΦ])

end Assn

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

/-- forget-↓, to a mode below. -/
theorem CDer.toMode_reg {μ μ' : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε : 𝓔.E Γ} (h : CDer Sg 𝓔 Ax (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDer Sg 𝓔 Ax (.reg μ' L r P ε) :=
  CDer.proof_toMode_reg h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDer.toMode_lab {μ μ' : Mode} {l k : S.LTy} {L : LTyR T.parts Γ l}
    {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k} (h : CDer Sg 𝓔 Ax (.lab μ L t M))
    (hμ : Mode.Below μ' μ) : CDer Sg 𝓔 Ax (.lab μ' L t M) :=
  CDer.proof_toMode_lab h hμ

/-- forget-↓, to a mode below, for the derivations with a set of rules. -/
theorem CDerOn.toMode_reg {R : Bool → CRuleD16 → Prop} (hf : R false .forgetReg) {μ μ' : Mode}
    {l : S.LTy}
    {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hμ : Mode.Below μ' μ) :
    CDerOn Sg 𝓔 Ax R (.reg μ' L r P ε) :=
  CDerOn.proof_toMode_reg hf h hμ

/-- forget-↓, to a mode below, for a label term. -/
theorem CDerOn.toMode_lab {R : Bool → CRuleD16 → Prop} (hf : R false .forgetLab) {μ μ' : Mode}
    {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hμ : Mode.Below μ' μ) :
    CDerOn Sg 𝓔 Ax R (.lab μ' L t M) :=
  CDerOn.proof_toMode_lab hf h hμ

/-- The exchange of an operation, beside a frame: the frame goes to the rest. -/
theorem _root_.SSA.Designated.Ref.OpSpec.Exch.frame {f : S.EOp} {sp : OpSpec T f} {Γ : Ctx S} {a : sp.AnnIn Γ}
    {v : Tm S .pure Γ (S.esrc f)} {e : Tm S .pure Γ sp.G} {F₀ : CAssn T Γ}
    {F' : CAssn T (S.etrg f :: Γ)} (h : OpSpec.Exch a v e F₀ F') (F : CAssn T Γ) :
    OpSpec.Exch a v e (F₀.star F) (F'.star F.wk) :=
  OpSpec.Exch.proof_frame h F

end Ref

end SSA.Specified
