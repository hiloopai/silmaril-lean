module

public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaStoup.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPartialRo.Conc.MetaStoup

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaStoup.lean
   Revision 60339516e2b6f1faa0aac140207081adfca4c53e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V60339516

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ}

theorem StoupRules.all (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) :
    StoupRules 𝒪 𝓔 Ax (fun _ _ => True) :=
  StoupRules.proof_all hlaw

theorem StoupRules.of_noEqEffect {R : Bool → CRuleD16 → Prop} (hS : ∀ c, c.isGen = true → R false c)
    (hP : CRuleD16.HasPart R) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) :
    StoupRules 𝒪 𝓔 Ax R :=
  StoupRules.proof_of_noEqEffect hS hP hE hE'

theorem StoupRules.wk_star {R : Bool → CRuleD16 → Prop} (H : StoupRules 𝒪 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    {F : CAssn T Γ} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wk (M.wk.star F.wk)) :=
  StoupRules.proof_wk_star H h A

theorem StoupRules.wkG_star {R : Bool → CRuleD16 → Prop} (H : StoupRules 𝒪 𝓔 Ax R) {μ : Mode}
    {l k : S.LTy} {L : LTyR T.parts Γ l} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    {F : CAssn T Γ} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t (M.star F))) (A : S.Ty) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ (L.wk (A := A)) t.wkG (M.wk.star F.wk)) :=
  StoupRules.proof_wkG_star H h A

/-- Substitute the stoup, preserving the framing and rule conditions in StoupRules. -/
theorem CDerOn.stoupOK {R₁ R : Bool → CRuleD16 → Prop} (H : StoupRules 𝒪 𝓔 Ax R)
    (hsub : ∀ b c, R₁ b c → R b c)
    (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv) {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R₁ j) : CJudg.StoupOK 𝒪 Ax R j :=
  CDerOn.proof_stoupOK H hsub hR h

section Statements

variable {R₁ R : Bool → CRuleD16 → Prop} {μ μ' : Mode} {l₀ l k : S.LTy}
  {L : LTyR T.parts Γ l₀} {M : LTyR T.parts Γ l} {t : CTm T Γ ξ l₀ (.lab l)}

section On

variable (H : StoupRules 𝒪 𝓔 Ax R) (hsub : ∀ b c, R₁ b c → R b c)
  (hR : ∀ c, R₁ false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include H hsub hR

theorem CDerOn.ssubstOn_frame_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn 𝒪 𝓔 Ax R (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  CDerOn.proof_ssubstOn_frame_reg H hsub hR hr hμ F ht

theorem CDerOn.ssubstOn_frame_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t (M.star F))) :
    CDerOn 𝒪 𝓔 Ax R (.lab μ' L (s.ssubst t) (K.star F)) :=
  CDerOn.proof_ssubstOn_frame_lab H hsub hR hs hμ F ht

theorem CDerOn.ssubstOn_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R₁ (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t M)) : CDerOn 𝒪 𝓔 Ax R (.reg μ' L (r.ssubst t) P ε) :=
  CDerOn.proof_ssubstOn_reg H hsub hR hr hμ ht

theorem CDerOn.ssubstOn_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R₁ (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t M)) : CDerOn 𝒪 𝓔 Ax R (.lab μ' L (s.ssubst t) K) :=
  CDerOn.proof_ssubstOn_lab H hsub hR hs hμ ht

end On

variable (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
  (hR : ∀ c, R false c → c ≠ .thenReg ∧ c ≠ .thenLab ∧ c ≠ .roInv)

include hlaw hR

theorem CDerOn.ssubst_frame_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer 𝒪 𝓔 Ax (.reg μ' L (r.ssubst t) (P.star F) ε) :=
  (hr.ssubstOn_frame_reg (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

theorem CDerOn.ssubst_frame_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ) (F : CAssn T Γ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t (M.star F))) :
    CDer 𝒪 𝓔 Ax (.lab μ' L (s.ssubst t) (K.star F)) :=
  (hs.ssubstOn_frame_lab (.all hlaw) (fun _ _ _ => trivial) hR hμ F ht.toOn).toCDer

theorem CDerOn.ssubst_reg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (hr : CDerOn 𝒪 𝓔 Ax R (.reg μ M r P ε)) (hμ : Mode.Below μ' μ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t M)) : CDer 𝒪 𝓔 Ax (.reg μ' L (r.ssubst t) P ε) :=
  CDerOn.proof_ssubst_reg hlaw hR hr hμ ht

theorem CDerOn.ssubst_lab {s : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (hs : CDerOn 𝒪 𝓔 Ax R (.lab μ M s K)) (hμ : Mode.Below μ' μ)
    (ht : CDer 𝒪 𝓔 Ax (.lab μ' L t M)) : CDer 𝒪 𝓔 Ax (.lab μ' L (s.ssubst t) K) :=
  CDerOn.proof_ssubst_lab hlaw hR hs hμ ht

theorem CDerOn.ssubst_eqReg {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (ht : CDer 𝒪 𝓔 Ax (.lab .part L t M))
    (ht' : CDer 𝒪 𝓔 Ax (.lab .part L t' M)) (hr : CDerOn 𝒪 𝓔 Ax R (.reg .part M r P ε))
    (hr' : CDerOn 𝒪 𝓔 Ax R (.reg .part M r' P ε')) (et : CDer 𝒪 𝓔 Ax (.eqLab b L t t' M))
    (er : CDer 𝒪 𝓔 Ax (.eqReg b M r r' P)) :
    CDer 𝒪 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t') P) :=
  CDerOn.proof_ssubst_eqReg hlaw hR ht ht' hr hr' et er

theorem CDerOn.ssubst_eqLab {b : Bool} {t' : CTm T Γ ξ l₀ (.lab l)} {s s' : CTm T Γ ξ l (.lab k)}
    {K : LTyR T.parts Γ k} (ht : CDer 𝒪 𝓔 Ax (.lab .part L t M))
    (ht' : CDer 𝒪 𝓔 Ax (.lab .part L t' M)) (hs : CDerOn 𝒪 𝓔 Ax R (.lab .part M s K))
    (hs' : CDerOn 𝒪 𝓔 Ax R (.lab .part M s' K)) (et : CDer 𝒪 𝓔 Ax (.eqLab b L t t' M))
    (es : CDer 𝒪 𝓔 Ax (.eqLab b M s s' K)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L (s.ssubst t) (s'.ssubst t') K) :=
  CDerOn.proof_ssubst_eqLab hlaw hR ht ht' hs hs' et es

end Statements

end Ref

end SSA.V60339516
