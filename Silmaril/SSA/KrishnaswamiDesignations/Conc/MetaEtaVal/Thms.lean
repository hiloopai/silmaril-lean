module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaBeta.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSimAt.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaEtaVal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEtaVal.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- The pair of the projections of a value, for the pair of the two newest variables: the two
substitutions denote the same map of environments. -/
theorem Interpretation.substEnv_pair_proj {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    I.substEnv ((Subst.pair (A := A) (B := B)).comp
      (((Subst.id Γ).cons (.letpair v (.var (.s .z)))).cons (.letpair v (.var .z)))) =
    I.substEnv ((Subst.id Γ).cons v) :=
  Interpretation.proof_substEnv_pair_proj v

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

/-- The side condition of `newlock` holds where the precondition has a state, in the form of the
induction. -/
theorem GenReg.newlock_precise_aux {t : CTm T Γ ξ l .reg}
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) ξ.c l .reg), t = .newlock R₀ r →
      ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) :=
  GenReg.proof_newlock_precise_aux h

/-- **The side condition of `newlock` holds where the precondition has a state**: if
`newlock[R]; r` is typed at `P` then `R` is precise at every environment at which `P` holds of some
state.  The rule asks no more (decision 41), so nothing is known of `R` at the other
environments. -/
theorem CDerOn.newlock_precise (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {R₀ : FmlIn T Γ}
    {r : CTm T (.base T.lck :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.newlock R₀ r) P ε)) :
    ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) :=
  GenReg.newlock_precise_aux (h.gen_reg hS hI hE hE') R₀ r rfl

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), ×-η, from left to right**: `Γ | k : L ⊢ let (x, y) = v; r[(x, y)/z] : P ! ε` gives
`Γ | k : L ⊢ r[v/z] : P ! ε`. -/
theorem CDerOn.prod_eta {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn.proof_prod_eta hS hI hE hE' h

omit hS hI hE hE' in
/-- The rule ×-η with the typing of the left side only. -/
theorem CDerOn.prodEta_left (hS : ∀ c, c.isGen = true → R false c)
    (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {b : Bool} (hc : R b .prodEta) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.letpair v (r.subst MSubst.pair)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.letpair v (r.subst MSubst.pair)) (r.subst₁ v) P) :=
  .prodEta hc h (h.prod_eta hS hI hE hE')

omit hI in
/-- **(S7), ×-η, from right to left**: `Γ | k : L ⊢ r[v/z] : P ! ε` gives
`Γ | k : L ⊢ let (x, y) = v; r[(x, y)/z] : P ! ε`.  The typing is
weakened by `x` and `y`; where `v = (x, y)` the term `r[v/z]` is `r[(x, y)/z]`
(`CDerOn.simAt`). -/
theorem CDerOn.prod_eta_conv (hl : R false .letpair) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.prod A B)}
    {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst MSubst.pair)) P ε) :=
  CDerOn.proof_prod_eta_conv hS hE hE' hl h

omit hI in
/-- **(S7), +-η, from right to left**: `Γ | k : L ⊢ r[v/z] : P ! ε` gives
`Γ | k : L ⊢ case v of x. r[ιl x/z] | y. r[ιr y/z] : P ! ε`. -/
theorem CDerOn.sum_eta_conv (hk : R false .case) {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOn Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  CDerOn.proof_sum_eta_conv hS hE hE' hk h

/-- **(S7), +-η, from left to right**: `Γ | k : L ⊢ case v of x. r[ιl x/z] | y. r[ιr y/z] : P ! ε`
gives `Γ | k : L ⊢ r[v/z] : P ! ε`.  The rule of `case` is inverted; in
each branch `r[ιl x/z]` is `r[v/z]` where `v = ιl x`, and `r[v/z]` does not have `x`: so it is
typed at `∃x. P ∧ v = ιl x`, and `P` is one of the two. -/
theorem CDerOn.sum_eta {A B : S.Ty} {v : Tm S .pure ξ.ctx (.sum A B)}
    {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn.proof_sum_eta hS hI hE hE' h

omit hI in
/-- The rule ×-η with the typing of the right side only. -/
theorem CDerOn.prodEta_right (hl : R false .letpair) {b : Bool} (hc : R b .prodEta) {A B : S.Ty}
    {v : Tm S .pure ξ.ctx (.prod A B)} {r : CTm T (.prod A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.letpair v (r.subst MSubst.pair)) (r.subst₁ v) P) :=
  .prodEta hc (h.prod_eta_conv hS hE hE' hl) h

/-- The rule +-η with the typing of the left side only. -/
theorem CDerOn.sumEta_left {b : Bool} (hc : R b .sumEta) {A B : S.Ty}
    {v : Tm S .pure ξ.ctx (.sum A B)} {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P) :=
  .sumEta hc h (h.sum_eta hS hI hE hE')

omit hI in
/-- The rule +-η with the typing of the right side only. -/
theorem CDerOn.sumEta_right (hk : R false .case) {b : Bool} (hc : R b .sumEta) {A B : S.Ty}
    {v : Tm S .pure ξ.ctx (.sum A B)} {r : CTm T (.sum A B :: Γ) ξ.c l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P) :=
  .sumEta hc (h.sum_eta_conv hS hE hE' hk) h

end Ref

end SSA.Designated
