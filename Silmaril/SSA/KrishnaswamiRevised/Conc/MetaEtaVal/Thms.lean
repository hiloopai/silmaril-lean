module

public import Silmaril.SSA.Krishnaswami.Conc.MetaEtaVal.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaBeta.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaEtaVal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEtaVal.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

variable {R : CRuleRev → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

/-- The side condition of `newlock` is asked at every environment, in the form of the induction. -/
theorem GenRegRev.newlock_precise_aux {t : CTm T Γ l .reg}
    (h : GenRegRev Sg Ax R (CDerOnRev Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) l .reg), t = .newlock R₀ r →
      (∀ γ, Precise T.sem (R₀.at γ)) ∨ P.Entails .bot :=
  GenRegRev.proof_newlock_precise_aux h

/-- **The side condition of `newlock` is asked at every environment**: if `newlock[R]; r` is typed
at `P` then `R` is precise at every environment, and not only where `P` holds, or `P` entails
`⊥`.  It is why a value cannot be replaced, in a typing, by one equal to it at the precondition
only. -/
theorem CDerOnRev.newlock_precise (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {R₀ : FmlIn T Γ}
    {r : CTm T (.base T.lck :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.newlock R₀ r) P ε)) :
    (∀ γ, Precise T.sem (R₀.at γ)) ∨ P.Entails .bot :=
  GenRegRev.newlock_precise_aux (h.gen_reg hS hI hE hE') R₀ r rfl

variable (hC : 𝓔.ThreadCongr) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hC hS hI hE hE'

/-- **(S7), ×-η, from left to right**: `Γ | k : L ⊢ let (x, y) = v; r[(x, y)/z] : P ! ε` gives
`Γ | k : L ⊢ r[v/z] : P ! ε`. -/
theorem CDerOnRev.prod_eta {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (.prod A B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOnRev.proof_prod_eta hC hS hI hE hE' h

omit hC hS hI hE hE' in
/-- The rule ×-η with the typing of the left side only. -/
theorem CDerOnRev.prodEta_left (hC : 𝓔.ThreadCongr) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) (hc : R .prodEta)
    {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)} {r : CTm T (.prod A B :: Γ) l .reg}
    (h : CDerOnRev Sg 𝓔 Ax R (.reg .part L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOnRev Sg 𝓔 Ax R (.eqReg b L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) P) :=
  .prodEta hc h (h.prod_eta hC hS hI hE hE')

end Ref

end SSA
