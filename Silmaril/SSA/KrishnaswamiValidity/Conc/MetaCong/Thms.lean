module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaCong.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaCong.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : Graded.CEffAlg T}

namespace Graded.CEffAlg

variable {Γ : Ctx S} {ξ : Comp Γ}

/-- (F10) for an effect with the predicates of a weakened one. -/
theorem wkBound_of {A : S.Ty} (P : CAssnD16 T (A :: Γ)) {ε : 𝓔.E Γ} {ε' : 𝓔.E (A :: Γ)}
    (f : (𝓔.fx ε').le (𝓔.fx (𝓔.wk (A := A) ε))) :
    ∃ δ : 𝓔.E Γ, 𝓔.le P ε' (𝓔.wk δ) ∧ (𝓔.fx δ).le (𝓔.fx ε) :=
  proof_wkBound_of P f

/-- The predicates of a sequence, in its second effect. -/
theorem fx_seq_right (g : 𝓔.E Γ) {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) :
    (𝓔.fx (𝓔.seq g δ)).le (𝓔.fx (𝓔.seq g ε)) :=
  proof_fx_seq_right g f

/-- The predicates of a sequence, in its first effect. -/
theorem fx_seq_left {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) (g : 𝓔.E Γ) :
    (𝓔.fx (𝓔.seq δ g)).le (𝓔.fx (𝓔.seq ε g)) :=
  proof_fx_seq_left f g

/-- The predicates of a join, in its first effect. -/
theorem fx_join_left {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) (g : 𝓔.E Γ) :
    (𝓔.fx (𝓔.join δ g)).le (𝓔.fx (𝓔.join ε g)) :=
  proof_fx_join_left f g

/-- The predicates of a join, in its second effect. -/
theorem fx_join_right (g : 𝓔.E Γ) {δ ε : 𝓔.E Γ} (f : (𝓔.fx δ).le (𝓔.fx ε)) :
    (𝓔.fx (𝓔.join g δ)).le (𝓔.fx (𝓔.join g ε)) :=
  proof_fx_join_right g f

/-- A join of two effects with the predicates of `φ` has them. -/
theorem fx_join_le {ε₁ ε₂ : 𝓔.E Γ} {φ : Fx} (f₁ : (𝓔.fx ε₁).le φ) (f₂ : (𝓔.fx ε₂).le φ) :
    (𝓔.fx (𝓔.join ε₁ ε₂)).le φ :=
  proof_fx_join_le f₁ f₂

end Graded.CEffAlg

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

section Follows

variable {R : Bool → CRuleD16 → Prop} {b : Bool} {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l}

/-- `refl`, from a typing in any mode. -/
theorem Graded.CDerOn.eqRefl_reg (hS : ∀ c, c.isGen = true → R false c) {r : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}
    {ε : 𝓔.E Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) : Graded.CDer Sg 𝓔 Ax (.eqReg b L r r P) :=
  Graded.CDerOn.proof_eqRefl_reg hS h

/-- `refl`, for a label term, from a typing in any mode. -/
theorem Graded.CDerOn.eqRefl_lab (hS : ∀ c, c.isGen = true → R false c) {k : S.LTy}
    {t : CTm9BA T Γ ξ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L t t M) :=
  Graded.CDerOn.proof_eqRefl_lab hS h

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode, with the
rules of its typing. -/
theorem Graded.CDerOn.fixTotal_body_on (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    Graded.CDerOn Sg 𝓔 Ax R (.lab .part (.prod K M.ex) t M.ex) :=
  Graded.CDerOn.proof_fixTotal_body_on hS ρ hρ h

/-- The body of a loop typed by `fix↓`, at the type of the loop in the partial mode. -/
theorem Graded.CDerOn.fixTotal_body (hS : ∀ c, c.isGen = true → R false c) {k k' : S.LTy} {O : S.Ty}
    {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts (O :: Γ) k'} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ (.prod K.wk (M.lower ρ hρ)) t.wkG M)) :
    Graded.CDer Sg 𝓔 Ax (.lab .part (.prod K M.ex) t M.ex) :=
  Graded.CDerOn.proof_fixTotal_body hS ρ hρ h

/-- An equation between two bodies at the types of `fix↓` is one at the type of the loop. -/
theorem Graded.CDer.fixTotal_eq {k k' : S.LTy} {O : S.Ty} {K : LTyRD16 T.parts Γ k}
    {M : LTyRD16 T.parts (O :: Γ) k'} {t t' : CTm9BA T Γ ξ (.prod k k') (.lab k')}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (e : Graded.CDer Sg 𝓔 Ax (.eqLab b (.prod K.wk (M.lower ρ hρ)) t.wkG t'.wkG M)) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b (.prod K M.ex) t t' M.ex) :=
  Graded.CDer.proof_fixTotal_eq ρ hρ e

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R)
  {Rel : CTmRel9BA T} (hsub : Rel.SubstClosed) {ν : Mode}
  (hb : ∀ j : Graded.CJudg T 𝓔, Graded.CDerOn Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν Rel)

include hS hI hE hE' hP hsub hb

/-- **An equation followsGraded a typing through a context.**  If the equation followsGraded every typing
for `Rel`, it does for a step of `Rel` at a subterm, under the formers of λ_lab and
`observe`. -/
theorem Graded.CDerOn.followsGraded {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) :
    j.Follows Sg Ax R b ν fun _ _ _ _ => CTm9BA.Cong Rel :=
  Graded.CDerOn.proof_followsGraded hS hI hE hE' hP hsub hb h

/-- **Several steps, for a region**: from the typing of the first term, in a mode that `ν` is
below, the equation between the first and the last, and the typing of the last in the mode `ν`,
at an effect with the predicates of the first. -/
theorem Graded.CDerOn.follows_steps_reg {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ) (hs : CTm9BA.Steps Rel r r') :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, Graded.CDerOn Sg 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  Graded.CDerOn.proof_follows_steps_reg hS hI hE hE' hP hsub hb h hν hs

/-- **Several steps, for a label term**: from the typing of the first term, in a mode that `ν` is
below, the equation between the first and the last, and the typing of the last in the mode
`ν`. -/
theorem Graded.CDerOn.follows_steps_lab {k : S.LTy} {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ) (hs : CTm9BA.Steps Rel t t') :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) ∧ Graded.CDerOn Sg 𝓔 Ax R (.lab ν L t' M) :=
  Graded.CDerOn.proof_follows_steps_lab hS hI hE hE' hP hsub hb h hν hs

end Follows

section Beta

variable {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair)

include hS hI hE hE' hP hF

/-- **The equation followsGraded every typing for the β rules of the mode `ν`**, by (S7): the right side
of a β rule has the type of the left side, with the rules of its typing, and for ⇒-β an effect
with the predicates of that of the left.  For stoup-β and fix-β that is (S4) with its conclusion in
the rules of the typing, so the set has the rules of the partial mode; for fix-β it has the rule
of a pair, since the unfolding has one. -/
theorem CTm9BA.Beta.followsGraded :
    ∀ j : Graded.CJudg T 𝓔, Graded.CDerOn Sg 𝓔 Ax R j → j.Follows Sg Ax R b ν (CTm9BA.Beta ν) :=
  CTm9BA.Beta.proof_followsGraded hS hI hE hE' hP hF

variable {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l}

/-- **(S8), several β steps, for a region.**  If `r` is typed at `P` in the mode `μ`, in a
derivation without `ro-inv` and `eq-effect`, `ν` is below `μ`, and `r'` comes from `r` by β steps
of the mode `ν` at any subterms under the formers of λ_lab, then `r = r' : P` is derivable, and
`r'` is typed at `P` in the mode `ν` with the same rules, at an effect with every predicate of that
of `r`.  At `ν = μ` the steps are let-β, ×-β, +-β, ∧-β, ⇒-β and stoup-β, and the mode is kept; at
the partial mode they have fix-β too, and the set of rules has the rule of a pair. -/
theorem Graded.CDerOn.beta_steps_reg {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (hν : Mode.Below ν μ)
    (hs : CTm9BA.Steps (CTm9BA.Beta ν) r r') :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E Γ, Graded.CDerOn Sg 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  h.follows_steps_reg hS hI hE hE' hP (CTm9BA.Beta.substClosed ν)
    (CTm9BA.Beta.followsGraded hS hI hE hE' hP hF) hν hs

/-- **(S8), several β steps, for a label term.** -/
theorem Graded.CDerOn.beta_steps_lab {k : S.LTy} {t t' : CTm9BA T Γ ξ l (.lab k)} {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)) (hν : Mode.Below ν μ)
    (hs : CTm9BA.Steps (CTm9BA.Beta ν) t t') :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) ∧ Graded.CDerOn Sg 𝓔 Ax R (.lab ν L t' M) :=
  h.follows_steps_lab hS hI hE hE' hP (CTm9BA.Beta.substClosed ν)
    (CTm9BA.Beta.followsGraded hS hI hE hE' hP hF) hν hs

/-- **(S8), for two regions with a common reduct.**  If `r` and `r'` are typed at `P`, each in
a derivation without `ro-inv` and `eq-effect`, in modes that `ν` is below, and reduce to one term
by β steps of the mode `ν`, then `r = r' : P` is derivable. -/
theorem Graded.CDerOn.beta_join_reg {μ' : Mode} {r r' w : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    {ε ε' : 𝓔.E Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε))
    (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg μ' L r' P ε')) (hν : Mode.Below ν μ) (hν' : Mode.Below ν μ')
    (hs : CTm9BA.Steps (CTm9BA.Beta ν) r w) (hs' : CTm9BA.Steps (CTm9BA.Beta ν) r' w) :
    Graded.CDer Sg 𝓔 Ax (.eqReg b L r r' P) :=
  .transReg (h.beta_steps_reg hS hI hE hE' hP hF hν hs).1
    (.symmReg (h'.beta_steps_reg hS hI hE hE' hP hF hν' hs').1)

/-- **(S8), for two label terms with a common reduct.** -/
theorem Graded.CDerOn.beta_join_lab {μ' : Mode} {k : S.LTy} {t t' w : CTm9BA T Γ ξ l (.lab k)}
    {M : LTyRD16 T.parts Γ k} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M))
    (h' : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L t' M)) (hν : Mode.Below ν μ) (hν' : Mode.Below ν μ')
    (hs : CTm9BA.Steps (CTm9BA.Beta ν) t w) (hs' : CTm9BA.Steps (CTm9BA.Beta ν) t' w) :
    Graded.CDer Sg 𝓔 Ax (.eqLab b L t t' M) :=
  .transLab (h.beta_steps_lab hS hI hE hE' hP hF hν hs).1
    (.symmLab (h'.beta_steps_lab hS hI hE hE' hP hF hν' hs').1)

end Beta

end Ref

/-! ### The terms of λ_lab -/

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W}

namespace Ref

variable {T : ThrModelD16 I}

variable {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {R : Bool → CRuleD16 → Prop} {b : Bool}
  (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg)
  (hE' : ¬ R false .eqEffectLab) (hP : CRuleD16.HasPart R) {ν : Mode}
  (hF : ν = .part → R false .pair) {Γ : Ctx S} {ξ : Comp Γ} {μ : Mode} {l : S.LTy}
      {L : LTyRD16 T.parts Γ l}

include hS hI hE hE' hP hF

/-- **(S8), several β steps, for a region of λ_lab.**  If `r` reduces to `r'` by β steps of the
mode `ν` at any subterms, and `r`, embedded, is typed at `P` in a mode that `ν` is below, in a
derivation without `ro-inv` and `eq-effect`, then `r = r'` in λ_lab, the equation of the embedded
terms is derivable at `P`, and `r'`, embedded, is typed at `P` in the mode `ν` with the same rules,
at an effect with every predicate of that of `r`.  The typings of the terms between are not
asked. -/
theorem _root_.SSA.LBeta.cder_regGraded {r r' : LTm S Γ l .reg}
    (hs : Relation.ReflTransGen (LBeta ν) r r') {P : CAssnD16 T Γ} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.emb9BA T) P ε)) (hν : Mode.Below ν μ) :
    LEqv r r' ∧ Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.emb9BA T) (r'.emb9BA T) P) ∧
      ∃ ε' : 𝓔.E Γ, Graded.CDerOn Sg 𝓔 Ax R (.reg ν L (r'.emb9BA T) P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε) :=
  ⟨LBeta.leqv_steps hs, h.beta_steps_reg hS hI hE hE' hP hF hν (LBeta.emb_steps9BA T hs)⟩

/-- **(S8), several β steps, for a label term of λ_lab.** -/
theorem _root_.SSA.LBeta.cder_labGraded {k : S.LTy} {t t' : LTm S Γ l (.lab k)}
    (hs : Relation.ReflTransGen (LBeta ν) t t') {M : LTyRD16 T.parts Γ k}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L (t.emb9BA T) M)) (hν : Mode.Below ν μ) :
    LEqv t t' ∧ Graded.CDer Sg 𝓔 Ax (.eqLab b L (t.emb9BA T) (t'.emb9BA T) M) ∧
      Graded.CDerOn Sg 𝓔 Ax R (.lab ν L (t'.emb9BA T) M) :=
  ⟨LBeta.leqv_steps hs, h.beta_steps_lab hS hI hE hE' hP hF hν (LBeta.emb_steps9BA T hs)⟩

/-- **(S8), for two regions of λ_lab with a common reduct.**  If `r` and `r'` reduce to one term
by β steps of the mode `ν`, and both, embedded, are typed at `P` in modes that `ν` is below, then
`r = r'` in λ_lab and the equation of the embedded terms is derivable at `P`. -/
theorem _root_.SSA.LBeta.cder_join_regGraded {μ' : Mode} {r r' w : LTm S Γ l .reg}
    (hs : Relation.ReflTransGen (LBeta ν) r w) (hs' : Relation.ReflTransGen (LBeta ν) r' w)
    {P : CAssnD16 T Γ} {ε ε' : 𝓔.E Γ} (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L (r.emb9BA T) P ε))
    (h' : Graded.CDerOn Sg 𝓔 Ax R (.reg μ' L (r'.emb9BA T) P ε')) (hν : Mode.Below ν μ)
    (hν' : Mode.Below ν μ') :
    LEqv r r' ∧ Graded.CDer Sg 𝓔 Ax (.eqReg b L (r.emb9BA T) (r'.emb9BA T) P) :=
  ⟨.trans (LBeta.leqv_steps hs) (.symm (LBeta.leqv_steps hs')),
    h.beta_join_reg hS hI hE hE' hP hF h' hν hν' (LBeta.emb_steps9BA T hs) (LBeta.emb_steps9BA T hs')⟩

/-- **(S8), for two label terms of λ_lab with a common reduct.** -/
theorem _root_.SSA.LBeta.cder_join_labGraded {μ' : Mode} {k : S.LTy} {t t' w : LTm S Γ l (.lab k)}
    (hs : Relation.ReflTransGen (LBeta ν) t w) (hs' : Relation.ReflTransGen (LBeta ν) t' w)
    {M : LTyRD16 T.parts Γ k} (h : Graded.CDerOn Sg 𝓔 Ax R (.lab μ L (t.emb9BA T) M))
    (h' : Graded.CDerOn Sg 𝓔 Ax R (.lab μ' L (t'.emb9BA T) M)) (hν : Mode.Below ν μ)
    (hν' : Mode.Below ν μ') :
    LEqv t t' ∧ Graded.CDer Sg 𝓔 Ax (.eqLab b L (t.emb9BA T) (t'.emb9BA T) M) :=
  ⟨.trans (LBeta.leqv_steps hs) (.symm (LBeta.leqv_steps hs')),
    h.beta_join_lab hS hI hE hE' hP hF h' hν hν' (LBeta.emb_steps9BA T hs) (LBeta.emb_steps9BA T hs')⟩

end Ref

end SSA
