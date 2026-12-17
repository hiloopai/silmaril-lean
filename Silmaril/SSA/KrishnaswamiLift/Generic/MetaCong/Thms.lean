module

public import Silmaril.SSA.KrishnaswamiLift.Generic.MetaCong.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.MetaCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

variable {𝒪 : OpSpecs T} {Ax : CAx T}

section Follows

variable {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
  {L : LTyR T.parts Γ l}

/-- `refl`, from a typing in any mode. -/
theorem CDerOn.eqRefl_reg (hS : ∀ c, c.isGen = true → R false c) {r : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    {ε : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) : CDer 𝒪 𝓔 Ax (.eqReg b L r r P) :=
  Proofs.CDerOn.eqRefl_reg hS h

/-- `refl`, for a label term, from a typing in any mode. -/
theorem CDerOn.eqRefl_lab (hS : ∀ c, c.isGen = true → R false c) {k : S.LTy}
    {t : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t M) :=
  Proofs.CDerOn.eqRefl_lab hS h

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode, with the
rules of its typing. -/
theorem CDerOn.fixTotal_body_on (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDerOn 𝒪 𝓔 Ax R (.lab .part (.prod K M.ex) t M.ex) :=
  Proofs.CDerOn.fixTotal_body_on hS ρ hρ h

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode. -/
theorem CDerOn.fixTotal_body (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {t : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    CDer 𝒪 𝓔 Ax (.lab .part (.prod K M.ex) t M.ex) :=
  Proofs.CDerOn.fixTotal_body hS ρ hρ h

/-- An equation between two bodies at the types of `fix↓` is one at the type of the loop. -/
theorem CDer.fixTotal_eq {k k' : S.LTy} {O : S.Ty} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts (O :: Γ) k'} {t t' : CTm T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (e : CDer 𝒪 𝓔 Ax (.eqLab b (.prod K.wk (M.lower ρ hρ)) t.wkG t'.wkG M)) :
    CDer 𝒪 𝓔 Ax (.eqLab b (.prod K M.ex) t t' M.ex) :=
  Proofs.CDer.fixTotal_eq ρ hρ e

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R)
  {Rel : CTmRel T} (hsub : Rel.SubstClosed) {ν : Mode}
  (hb : ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν Rel j)
include hS hI hE hE' hP hsub hb

/-- **An equation follows a typing through a context.**  If the equation follows every typing
for `Rel`, it does for a step of `Rel` at a subterm, under the formers of λ_lab and
`observe`. -/
theorem CDerOn.follows {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CJudg.Follows 𝒪 Ax R b ν (fun _ _ _ _ => CTm.Cong Rel) j :=
  Proofs.CDerOn.follows hS hI hE hE' hP hsub hb h

/-- **Several steps, for a region**: from the typing of the first term, in a mode that `ν` is
below, the equation between the first and the last, and the typing of the last in the mode `ν`,
at an effect with the predicates of the first. -/
theorem CDerOn.follows_steps_reg {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel r r') :
    CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  Proofs.CDerOn.follows_steps_reg hS hI hE hE' hP hsub hb h hν hs

/-- **Several steps, for a label term**: from the typing of the first term, in a mode that `ν` is
below, the equation between the first and the last, and the typing of the last in the mode
`ν`. -/
theorem CDerOn.follows_steps_lab {k : S.LTy} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ) (hs : CTm.Steps Rel t t') :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t' M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M) :=
  Proofs.CDerOn.follows_steps_lab hS hI hE hE' hP hsub hb h hν hs

end Follows

section Beta

variable {𝒪 : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair)
include hS hI hE hE' hP hF

/-- **The equation follows every typing for the β rules of the mode `ν`**, by (S7): the right side
of a β rule has the type of the left side, with the rules of its typing, and for ⇒-β an effect
with the predicates of that of the left.  For stoup-β and fix-β that is (S4) with its conclusion in
the rules of the typing, so the set has the rules of the partial mode; for fix-β it has the rule
of a pair, since the unfolding has one. -/
theorem CTm.Beta.follows :
    ∀ j : CJudg T 𝓔, CDerOn 𝒪 𝓔 Ax R j → CJudg.Follows 𝒪 Ax R b ν (CTm.Beta ν) j :=
  Proofs.CTm.Beta.follows hS hI hE hE' hP hF

variable {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- **(S8), several β steps, for a region.**  If `r` is typed at `P` in the mode `μ`, in a
derivation without `ro-inv` and `eq-effect`, `ν` is below `μ`, and `r'` comes from `r` by β steps
of the mode `ν` at any subterms under the formers of λ_lab, then `r = r' : P` is derivable, and
`r'` is typed at `P` in the mode `ν` with the same rules, at an effect with every predicate of that
of `r`.  At `ν = μ` the steps are let-β, ×-β, +-β, ∧-β, ⇒-β and stoup-β, and the mode is kept; at
the partial mode they have fix-β too, and the set of rules has the rule of a pair. -/
theorem CDerOn.beta_steps_reg {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hs : CTm.Steps (CTm.Beta ν) r r') :
    CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  (CDerOn.follows_steps_reg (h := h)) hS hI hE hE' hP (CTm.Beta.substClosed ν)
    (CTm.Beta.follows hS hI hE hE' hP hF) hν hs

/-- **(S8), several β steps, for a label term.** -/
theorem CDerOn.beta_steps_lab {k : S.LTy} {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hs : CTm.Steps (CTm.Beta ν) t t') :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t' M) ∧ CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M) :=
  (CDerOn.follows_steps_lab (h := h)) hS hI hE hE' hP (CTm.Beta.substClosed ν)
    (CTm.Beta.follows hS hI hE hE' hP hF) hν hs

/-- **(S8), for two regions with a common reduct.**  If `r` and `r'` are typed at `P`, each in
a derivation without `ro-inv` and `eq-effect`, in modes that `ν` is below, and reduce to one term
by β steps of the mode `ν`, then `r = r' : P` is derivable. -/
theorem CDerOn.beta_join_reg {μ' : Mode} {r r' w : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    {ε ε' : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L r P ε))
    (h' : CDerOn 𝒪 𝓔 Ax R (.reg μ' L r' P ε')) (hν : Mode.Below ν μ) (hν' : Mode.Below ν μ')
    (hs : CTm.Steps (CTm.Beta ν) r w) (hs' : CTm.Steps (CTm.Beta ν) r' w) :
    CDer 𝒪 𝓔 Ax (.eqReg b L r r' P) :=
  .transReg ((CDerOn.beta_steps_reg (h := h)) hS hI hE hE' hP hF hν hs).1
    (.symmReg ((CDerOn.beta_steps_reg (h := h')) hS hI hE hE' hP hF hν' hs').1)

/-- **(S8), for two label terms with a common reduct.** -/
theorem CDerOn.beta_join_lab {μ' : Mode} {k : S.LTy} {t t' w : CTm T Γ ξ l (.lab k)}
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L t M))
    (h' : CDerOn 𝒪 𝓔 Ax R (.lab μ' L t' M)) (hν : Mode.Below ν μ) (hν' : Mode.Below ν μ')
    (hs : CTm.Steps (CTm.Beta ν) t w) (hs' : CTm.Steps (CTm.Beta ν) t' w) :
    CDer 𝒪 𝓔 Ax (.eqLab b L t t' M) :=
  .transLab ((CDerOn.beta_steps_lab (h := h)) hS hI hE hE' hP hF hν hs).1
    (.symmLab ((CDerOn.beta_steps_lab (h := h')) hS hI hE hE' hP hF hν' hs').1)

end Beta

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T} {𝒪 : OpSpecs T} {Ax : CAx T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
      {L : LTyR T.parts Γ l}
include hS hI hE hE' hP hF

/-- **(S8), several β steps, for a region of λ_lab.**  If `r` reduces to `r'` by β steps of the
mode `ν` at any subterms, and `r`, embedded, is typed at `P` in a mode that `ν` is below, in a
derivation without `ro-inv` and `eq-effect`, then `r = r'` in λ_lab, the equation of the embedded
terms is derivable at `P`, and `r'`, embedded, is typed at `P` in the mode `ν` with the same rules,
at an effect with every predicate of that of `r`.  The typings of the terms between are not
asked. -/
theorem _root_.SSA.V2cf150ea.LBeta.cder_reg {r r' : LTm S Γ l .reg}
    (hs : Relation.ReflTransGen (LBeta ν) r r') {P : CAssn T Γ} {ε : 𝓔.E Γ}
    (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (Designated.LTm.emb T r) P ε)) (hν : Mode.Below ν μ) :
    LEqv r r' ∧ CDer 𝒪 𝓔 Ax (.eqReg b L (Designated.LTm.emb T r) (Designated.LTm.emb T r') P) ∧
      ∃ ε' : 𝓔.E Γ, CDerOn 𝒪 𝓔 Ax R (.reg ν L (Designated.LTm.emb T r') P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  ⟨LBeta.leqv_steps hs, (CDerOn.beta_steps_reg (h := h)) hS hI hE hE' hP hF hν (Designated.LBeta.emb_steps T hs)⟩

/-- **(S8), several β steps, for a label term of λ_lab.** -/
theorem _root_.SSA.V2cf150ea.LBeta.cder_lab {k : S.LTy} {t t' : LTm S Γ l (.lab k)}
    (hs : Relation.ReflTransGen (LBeta ν) t t') {M : LTyR T.parts Γ k}
    (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (Designated.LTm.emb T t) M)) (hν : Mode.Below ν μ) :
    LEqv t t' ∧ CDer 𝒪 𝓔 Ax (.eqLab b L (Designated.LTm.emb T t) (Designated.LTm.emb T t') M) ∧
      CDerOn 𝒪 𝓔 Ax R (.lab ν L (Designated.LTm.emb T t') M) :=
  ⟨LBeta.leqv_steps hs, (CDerOn.beta_steps_lab (h := h)) hS hI hE hE' hP hF hν (Designated.LBeta.emb_steps T hs)⟩

/-- **(S8), for two regions of λ_lab with a common reduct.**  If `r` and `r'` reduce to one term
by β steps of the mode `ν`, and both, embedded, are typed at `P` in modes that `ν` is below, then
`r = r'` in λ_lab and the equation of the embedded terms is derivable at `P`. -/
theorem _root_.SSA.V2cf150ea.LBeta.cder_join_reg {μ' : Mode} {r r' w : LTm S Γ l .reg}
    (hs : Relation.ReflTransGen (LBeta ν) r w) (hs' : Relation.ReflTransGen (LBeta ν) r' w)
    {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} (h : CDerOn 𝒪 𝓔 Ax R (.reg μ L (Designated.LTm.emb T r) P ε))
    (h' : CDerOn 𝒪 𝓔 Ax R (.reg μ' L (Designated.LTm.emb T r') P ε')) (hν : Mode.Below ν μ)
    (hν' : Mode.Below ν μ') :
    LEqv r r' ∧ CDer 𝒪 𝓔 Ax (.eqReg b L (Designated.LTm.emb T r) (Designated.LTm.emb T r') P) :=
  ⟨.trans (LBeta.leqv_steps hs) (.symm (LBeta.leqv_steps hs')),
    (CDerOn.beta_join_reg (h := h)) hS hI hE hE' hP hF h' hν hν' (Designated.LBeta.emb_steps T hs) (Designated.LBeta.emb_steps T hs')⟩

/-- **(S8), for two label terms of λ_lab with a common reduct.** -/
theorem _root_.SSA.V2cf150ea.LBeta.cder_join_lab {μ' : Mode} {k : S.LTy} {t t' w : LTm S Γ l (.lab k)}
    (hs : Relation.ReflTransGen (LBeta ν) t w) (hs' : Relation.ReflTransGen (LBeta ν) t' w)
    {M : LTyR T.parts Γ k} (h : CDerOn 𝒪 𝓔 Ax R (.lab μ L (Designated.LTm.emb T t) M))
    (h' : CDerOn 𝒪 𝓔 Ax R (.lab μ' L (Designated.LTm.emb T t') M)) (hν : Mode.Below ν μ)
    (hν' : Mode.Below ν μ') :
    LEqv t t' ∧ CDer 𝒪 𝓔 Ax (.eqLab b L (Designated.LTm.emb T t) (Designated.LTm.emb T t') M) :=
  ⟨.trans (LBeta.leqv_steps hs) (.symm (LBeta.leqv_steps hs')),
    (CDerOn.beta_join_lab (h := h)) hS hI hE hE' hP hF h' hν hν' (Designated.LBeta.emb_steps T hs) (Designated.LBeta.emb_steps T hs')⟩

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDer
export SSA.V2cf150ea.Ref.CDer (fixTotal_eq)
end SSA.V60339516.Ref.CDer

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (beta_join_lab beta_join_reg beta_steps_lab beta_steps_reg eqRefl_lab
  eqRefl_reg fixTotal_body fixTotal_body_on follows follows_steps_lab follows_steps_reg)
end SSA.V60339516.Ref.CDerOn
