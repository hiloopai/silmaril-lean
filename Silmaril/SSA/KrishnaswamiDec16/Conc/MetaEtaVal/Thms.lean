module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaBeta.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaEtaVal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEtaVal.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T} {Sg : SpecsD16 I} {Ax : CAxD16 T} {Γ : Ctx S}

/-- The pair of the projections of a value, for the pair of the two newest variables: the two
substitutions denote the same map of environments. -/
theorem ModelD16.substEnv_pair_proj {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    I.substEnv ((Subst.pair (A := A) (B := B)).comp
      (((Subst.id Γ).cons (.letpair v (.var (.s .z)))).cons (.letpair v (.var .z)))) =
    I.substEnv ((Subst.id Γ).cons v) :=
  ModelD16.proof_substEnv_pair_proj v

variable {R : Bool → CRuleD16 → Prop} {μ : Mode} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {ε : 𝓔.E Γ}

/-- The side condition of `newlock` holds where the precondition has a state, in the form of the
induction. -/
theorem GenRegD16.newlock_precise_aux {t : CTmD16 T Γ l .reg}
    (h : GenRegD16 Sg Ax R (CDerOnD16 Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlInD16 T Γ) (r : CTmD16 T (.base T.lck :: Γ) l .reg), t = .newlock R₀ r →
      ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) :=
  GenRegD16.proof_newlock_precise_aux h

/-- **The side condition of `newlock` holds where the precondition has a state**: if
`newlock[R]; r` is typed at `P` then `R` is precise at every environment at which `P` holds of some
state.  The rule asks no more (decision 41), so nothing is known of `R` at the other
environments. -/
theorem CDerOnD16.newlock_precise (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
    (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab) {R₀ : FmlInD16 T Γ}
    {r : CTmD16 T (.base T.lck :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.newlock R₀ r) P ε)) :
    ∀ γ, (P.sat γ).Nonempty → Precise T.sem (R₀.at γ) :=
  GenRegD16.newlock_precise_aux (h.gen_reg hS hI hE hE') R₀ r rfl

variable (hS : ∀ c, c.isGen = true → R false c) (hI : ¬ R false .roInv)
  (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)

include hS hI hE hE'

/-- **(S7), ×-η, from left to right**: `Γ | k : L ⊢ let (x, y) = v; r[(x, y)/z] : P ! ε` gives
`Γ | k : L ⊢ r[v/z] : P ! ε`. -/
theorem CDerOnD16.prod_eta {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (.prod A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOnD16.proof_prod_eta hS hI hE hE' h

omit hS hI hE hE' in
/-- The rule ×-η with the typing of the left side only. -/
theorem CDerOnD16.prodEta_left (hS : ∀ c, c.isGen = true → R false c)
    (hI : ¬ R false .roInv) (hE : ¬ R false .eqEffectReg) (hE' : ¬ R false .eqEffectLab)
    {b : Bool} (hc : R b .prodEta) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (.prod A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) P) :=
  .prodEta hc h (h.prod_eta hS hI hE hE')

omit hI in
/-- **(S7), ×-η, from right to left**: `Γ | k : L ⊢ r[v/z] : P ! ε` gives
`Γ | k : L ⊢ let (x, y) = v; r[(x, y)/z] : P ! ε`.  The typing is
weakened by `x` and `y`; where `v = (x, y)` the term `r[v/z]` is `r[(x, y)/z]`
(`CDerOn.simAt`). -/
theorem CDerOnD16.prod_eta_conv (hl : R false .letpair) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTmD16 T (.prod A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst Subst.pair)) P ε) :=
  CDerOnD16.proof_prod_eta_conv hS hE hE' hl h

omit hI in
/-- **(S7), +-η, from right to left**: `Γ | k : L ⊢ r[v/z] : P ! ε` gives
`Γ | k : L ⊢ case v of x. r[ιl x/z] | y. r[ιr y/z] : P ! ε`. -/
theorem CDerOnD16.sum_eta_conv (hk : R false .case) {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r : CTmD16 T (.sum A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε) :=
  CDerOnD16.proof_sum_eta_conv hS hE hE' hk h

/-- **(S7), +-η, from left to right**: `Γ | k : L ⊢ case v of x. r[ιl x/z] | y. r[ιr y/z] : P ! ε`
gives `Γ | k : L ⊢ r[v/z] : P ! ε`.  The rule of `case` is inverted; in
each branch `r[ιl x/z]` is `r[v/z]` where `v = ιl x`, and `r[v/z]` does not have `x`: so it is
typed at `∃x. P ∧ v = ιl x`, and `P` is one of the two. -/
theorem CDerOnD16.sum_eta {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r : CTmD16 T (.sum A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R
      (.reg μ L (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOnD16.proof_sum_eta hS hI hE hE' h

omit hI in
/-- The rule ×-η with the typing of the right side only. -/
theorem CDerOnD16.prodEta_right (hl : R false .letpair) {b : Bool} (hc : R b .prodEta) {A B : S.Ty}
    {v : Tm S .pure Γ (.prod A B)} {r : CTmD16 T (.prod A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) P) :=
  .prodEta hc (h.prod_eta_conv hS hE hE' hl) h

/-- The rule +-η with the typing of the left side only. -/
theorem CDerOnD16.sumEta_left {b : Bool} (hc : R b .sumEta) {A B : S.Ty}
    {v : Tm S .pure Γ (.sum A B)} {r : CTmD16 T (.sum A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P) :=
  .sumEta hc h (h.sum_eta hS hI hE hE')

omit hI in
/-- The rule +-η with the typing of the right side only. -/
theorem CDerOnD16.sumEta_right (hk : R false .case) {b : Bool} (hc : R b .sumEta) {A B : S.Ty}
    {v : Tm S .pure Γ (.sum A B)} {r : CTmD16 T (.sum A B :: Γ) l .reg}
    (h : CDerOnD16 Sg 𝓔 Ax R (.reg .part L (r.subst₁ v) P ε)) :
    CDerOnD16 Sg 𝓔 Ax R (.eqReg b L
      (.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))) (r.subst₁ v) P) :=
  .sumEta hc (h.sum_eta_conv hS hE hE' hk) h

end Ref

end SSA
