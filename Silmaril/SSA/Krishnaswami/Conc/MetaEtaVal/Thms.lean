module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRewrite.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaBeta.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.MetaEtaVal

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEtaVal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# ×-η, from left to right (notes/concurrent/theorems.md (S7))

`let (x, y) = v; r[(x, y)/z]` typed gives `r[v/z]` typed, at the same type, assertion and effect.
The rule of `letpair` is inverted; the two projections of `v`, which are pure terms, are
substituted for `x` and `y` by (S3); and `(π₁ v, π₂ v)` is replaced by `v`, which has the same
meaning in every environment (`CDerOn.sim`).

From right to left it is not true of the rules, and +-η is not true in either direction: the side
conditions of `exhale`, `observe`, `fork` and `newlock` are asked of the annotation at every
environment.  A formula `R(z)` that is precise exactly when `z = p` types `newlock[R(p)]` and not
the body `newlock[R((x, y))]`; and a formula precise exactly at the right injections types both
branches of `case v of ιl x. newlock[R(ιl x)] | ιr y. newlock[R(ιr y)]` at an assertion that says
`v` is a right injection (the left branch is typed by `⊥`), and not `newlock[R(v)]`.

* `CDerOn.newlock_precise`: a typing of `newlock[R]; r` at an assertion that does not entail `⊥`
  has `R` precise at every environment.  It is what the examples above rest on.
* `CDerOn.prod_eta`: **(S7), ×-η, from left to right.**
* `CDerOn.prodEta_left`: the rule ×-η with the typing of the left side only.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- The pair of the projections of a value, for the pair of the two newest variables: the two
substitutions denote the same map of environments. -/
theorem Model.substEnv_pair_proj {A B : S.Ty} (v : Tm S .pure Γ (.prod A B)) :
    I.substEnv ((Subst.pair (A := A) (B := B)).comp
      (((Subst.id Γ).cons (.letpair v (.var (.s .z)))).cons (.letpair v (.var .z)))) =
    I.substEnv ((Subst.id Γ).cons v) :=
  Model.proof_substEnv_pair_proj v

variable {R : CRule → Prop} {μ : Mode} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {ε : 𝓔.E Γ}

/-- The side condition of `newlock` is asked at every environment, in the form of the induction. -/
theorem GenReg.newlock_precise_aux {t : CTm T Γ l .reg}
    (h : GenReg Sg Ax R (CDerOn Sg 𝓔 Ax R) μ L t P ε) :
    ∀ (R₀ : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) l .reg), t = .newlock R₀ r →
      (∀ γ, Precise T.sem (R₀.at γ)) ∨ P.Entails .bot :=
  GenReg.proof_newlock_precise_aux h

/-- **The side condition of `newlock` is asked at every environment**: if `newlock[R]; r` is typed
at `P` then `R` is precise at every environment, and not only where `P` holds, or `P` entails
`⊥`.  It is why a value cannot be replaced, in a typing, by one equal to it at the precondition
only. -/
theorem CDerOn.newlock_precise (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
    (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) {R₀ : FmlIn T Γ}
    {r : CTm T (.base T.lck :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.newlock R₀ r) P ε)) :
    (∀ γ, Precise T.sem (R₀.at γ)) ∨ P.Entails .bot :=
  GenReg.newlock_precise_aux (h.gen_reg hS hI hE hE') R₀ r rfl

variable (hC : 𝓔.ThreadCongr) (hS : ∀ c, c.isGen = true → R c) (hI : ¬ R .roInv)
  (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab)

include hC hS hI hE hE'

/-- **(S7), ×-η, from left to right**: `Γ | k : L ⊢ let (x, y) = v; r[(x, y)/z] : P ! ε` gives
`Γ | k : L ⊢ r[v/z] : P ! ε`. -/
theorem CDerOn.prod_eta {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (.prod A B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg μ L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.reg μ L (r.subst₁ v) P ε) :=
  CDerOn.proof_prod_eta hC hS hI hE hE' h

omit hC hS hI hE hE' in
/-- The rule ×-η with the typing of the left side only. -/
theorem CDerOn.prodEta_left (hC : 𝓔.ThreadCongr) (hS : ∀ c, c.isGen = true → R c)
    (hI : ¬ R .roInv) (hE : ¬ R .eqEffectReg) (hE' : ¬ R .eqEffectLab) (hc : R .prodEta)
    {b : Bool} {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)} {r : CTm T (.prod A B :: Γ) l .reg}
    (h : CDerOn Sg 𝓔 Ax R (.reg .part L (.letpair v (r.subst Subst.pair)) P ε)) :
    CDerOn Sg 𝓔 Ax R (.eqReg b L (.letpair v (r.subst Subst.pair)) (r.subst₁ v) P) :=
  .prodEta hc h (h.prod_eta hC hS hI hE hE')

end Ref

end SSA
