module

public import Silmaril.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaCong.Defs
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.Generic.Calculus.Conc.MetaCong

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaCong.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

section Follows

variable {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
  {L : LTyR T.parts Γ l}

theorem CDerOn.eqRefl_reg (hS : ∀ c, c.isGen = true → R false c) {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqReg b L r r P) :=
  CDerOn.proof_eqRefl_reg hS h

theorem CDerOn.eqRefl_lab (hS : ∀ c, c.isGen = true → R false c) {k : S.LTy}
    {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b L t t M) :=
  CDerOn.proof_eqRefl_lab hS h

theorem CDerOn.fixTotal_body_on (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod K M.ex) t M.ex) :=
  CDerOn.proof_fixTotal_body_on hS ρ hρ h

theorem CDerOn.fixTotal_body (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.lab .part (.prod K M.ex) t M.ex) :=
  CDerOn.proof_fixTotal_body hS ρ hρ h

theorem CDer.fixTotal_eq {k k' : S.LTy} {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'} {t t' : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (e : CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b (.prod K.wk (M.lower ρ hρ)) t.wkG t'.wkG M)) :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b (.prod K M.ex) t t' M.ex) :=
  CDer.proof_fixTotal_eq ρ hρ e

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ∀ b, ¬ R b .eqEffectReg) (hE' : ∀ b, ¬ R b .eqEffectLab) (hP : CRuleD16.HasPart R)
  {Rel : CTmRel T} (hsub : Rel.SubstClosed) {ν : Mode}
  (hb : ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν Rel j)

include hS hI hE hE' hP hsub hb

theorem CDerOn.follows {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CJudg.Follows 𝒪 Ax R b ν (fun _ _ _ _ => CTm.Cong Rel) j :=
  CDerOn.proof_follows hS hI hE hE' hP hsub hb h

theorem CDerOn.follows_steps_reg {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel r r') :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  CDerOn.proof_follows_steps_reg hS hI hE hE' hP hsub hb h hν hs

theorem CDerOn.follows_steps_lab {k : S.LTy} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel t t') :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b L t t' M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M) :=
  CDerOn.proof_follows_steps_lab hS hI hE hE' hP hsub hb h hν hs

end Follows

section Beta

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ∀ b, ¬ R b .eqEffectReg)
  (hE' : ∀ b, ¬ R b .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair)

include hS hI hE hE' hP hF

theorem CTm.Beta.follows :
    ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν (CTm.Beta ν) j :=
  CTm.Beta.proof_follows hS hI hE hE' hP hF

variable {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem CDerOn.beta_steps_reg {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hs : CTm.Steps (CTm.Beta ν) r r') :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  h.follows_steps_reg hS hI hE hE' hP (CTm.Beta.substClosed ν)
    (CTm.Beta.follows hS hI hE hE' hP hF) hν hs

theorem CDerOn.beta_steps_lab {k : S.LTy} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hs : CTm.Steps (CTm.Beta ν) t t') :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b L t t' M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M) :=
  h.follows_steps_lab hS hI hE hE' hP (CTm.Beta.substClosed ν)
    (CTm.Beta.follows hS hI hE hE' hP hF) hν hs

theorem CDerOn.beta_join_reg {μ' : Mode} {r r' w : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε ε' : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε))
    (h' : CDerOn 𝒪 𝓔 Ax R (.reg μ' L r' P ε')) (hν : Mode.Below ν μ) (hν' : Mode.Below ν μ')
    (hs : CTm.Steps (CTm.Beta ν) r w) (hs' : CTm.Steps (CTm.Beta ν) r' w) :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqReg b L r r' P) :=
  .transReg (Or.inr rfl) (h.beta_steps_reg hS hI hE hE' hP hF hν hs).1
    (.symmReg (Or.inr rfl) (h'.beta_steps_reg hS hI hE hE' hP hF hν' hs').1)

theorem CDerOn.beta_join_lab {μ' : Mode} {k : S.LTy} {t t' w : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M))
    (h' : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t' M)) (hν : Mode.Below ν μ) (hν' : Mode.Below ν μ')
    (hs : CTm.Steps (CTm.Beta ν) t w) (hs' : CTm.Steps (CTm.Beta ν) t' w) :
    CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b L t t' M) :=
  .transLab (Or.inr rfl) (h.beta_steps_lab hS hI hE hE' hP hF hν hs).1
    (.symmLab (Or.inr rfl) (h'.beta_steps_lab hS hI hE hE' hP hF hν' hs').1)

end Beta

end Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Designated.Ref.Interpretation 𝔸 𝒟 W}

namespace Ref

variable {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ∀ b, ¬ R b .eqEffectReg)
  (hE' : ∀ b, ¬ R b .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
      {L : LTyR T.parts Γ l}

include hS hI hE hE' hP hF

theorem _root_.SSA.Va743ddf4.LBeta.cder_reg {r r' : LTm S Γ l .reg}
    (hs : Relation.ReflTransGen (LBeta ν) r r') {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (Designated.LTm.emb T r) P ε)) (hν : Mode.Below ν μ) :
    LEqv r r' ∧ CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqReg b L (Designated.LTm.emb T r) (Designated.LTm.emb T r') P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L (Designated.LTm.emb T r') P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  ⟨LBeta.leqv_steps hs, h.beta_steps_reg hS hI hE hE' hP hF hν (Designated.LBeta.emb_steps T hs)⟩

theorem _root_.SSA.Va743ddf4.LBeta.cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)}
    (hs : Relation.ReflTransGen (LBeta ν) t t') {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (Designated.LTm.emb T t) M)) (hν : Mode.Below ν μ) :
    LEqv t t' ∧ CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b L (Designated.LTm.emb T t) (Designated.LTm.emb T t') M) ∧
      CDerOn 𝒪 𝓔 Ax R (.lab ν L (Designated.LTm.emb T t') M) :=
  ⟨LBeta.leqv_steps hs, h.beta_steps_lab hS hI hE hE' hP hF hν (Designated.LBeta.emb_steps T hs)⟩

theorem _root_.SSA.Va743ddf4.LBeta.cder_join_reg {μ' : Mode} {r r' w : LTm S Γ l .reg}
    (hs : Relation.ReflTransGen (LBeta ν) r w) (hs' : Relation.ReflTransGen (LBeta ν) r' w)
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (Designated.LTm.emb T r) P ε))
    (h' : CDerOn 𝒪 𝓔 Ax R (.reg μ' L (Designated.LTm.emb T r') P ε')) (hν : Mode.Below ν μ)
    (hν' : Mode.Below ν μ') :
    LEqv r r' ∧ CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqReg b L (Designated.LTm.emb T r) (Designated.LTm.emb T r') P) :=
  ⟨.trans (LBeta.leqv_steps hs) (.symm (LBeta.leqv_steps hs')),
    h.beta_join_reg hS hI hE hE' hP hF h' hν hν' (Designated.LBeta.emb_steps T hs) (Designated.LBeta.emb_steps T hs')⟩

theorem _root_.SSA.Va743ddf4.LBeta.cder_join_lab {μ' : Mode} {k : S.LTy} {t t' w : LTm S Γ l (.lab k)}
    (hs : Relation.ReflTransGen (LBeta ν) t w) (hs' : Relation.ReflTransGen (LBeta ν) t' w)
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (Designated.LTm.emb T t) M))
    (h' : CDerOn 𝒪 𝓔 Ax R (.lab μ' L (Designated.LTm.emb T t') M)) (hν : Mode.Below ν μ)
    (hν' : Mode.Below ν μ') :
    LEqv t t' ∧ CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b L (Designated.LTm.emb T t) (Designated.LTm.emb T t') M) :=
  ⟨.trans (LBeta.leqv_steps hs) (.symm (LBeta.leqv_steps hs')),
    h.beta_join_lab hS hI hE hE' hP hF h' hν hν' (Designated.LBeta.emb_steps T hs) (Designated.LBeta.emb_steps T hs')⟩

end Ref

end SSA.Va743ddf4
