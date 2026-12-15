module

public import Silmaril.SSA.Krishnaswami.Conc.MetaLawWeaken.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaEta.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (S7) ⇒-η (notes/concurrent/theorems.md 6.1)

For a derivation without `ro-inv` and `eq-effect`, with a set of rules that has those of the block
of (S6).

* `CDerOn.arr_eta`: **⇒-η, from left to right**: `λx. t x : (x : A) ⇒ P ! φ` gives `P ⊢ ⊥` or
  `t : (x : A) ⇒ P ! φ`.  The body `t x` has the type `P₀` of the rule at an effect `ε`; `t`, weakened,
  has a type `(x' : A) ⇒ P' ! φ'` with `P₀ ⊢ P'[x/x']` and `φ' ≤ ε`, and the rule `∃` of a label term
  takes the weakening away.  Where `P₀ ⊢ ⊥` the body has every effect, and `t` has not the type
  `(x : A) ⇒ ⊥ ! φ` for every `φ`: subtyping keeps the predicates.
* `CDerOn.arr_eta_inv`: **from right to left**: `t : (x : A) ⇒ P ! φ` gives `λx. t x` at the type, if
  some effect has the predicates of `φ` exactly: the rule of `λ` gives the predicates of the effect
  of the body.
* `CDerOn.arrEta_left`, `CDerOn.arrEta_right`: the rule of equality with the typing of one side.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T} {Γ : Ctx S}

/-- What ⇒-η says of a label term and a type, from left to right. -/
def ArrEta (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (R : CRule → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ t : CTm T Γ l (.lab (.arr A)),
      r = .app t.wk (.var .z) →
      P.Entails .bot ∨ CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))
  | _, _, _ => True

end Ref

end SSA
