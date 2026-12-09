module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.Extension.Defs
public import Silmaril.Raw.SSA.Isotope.LambdaSSA.Purity

/-! # β for certified pure operands

The native value β (`Paper` `cfgEta`/`caseValue`, `let_beta_branch`) requires
the bound operand to be an SSA branch value. `Step pe` is the narrowly typed
native seed that substitutes a **certified pure operand** (`Tm.Pure pe a`:
every primitive occurrence has the pure effect `pe`, for instance a pure
generator application or a test) into an arbitrary region body:

  `let x = a in r  ⟶  r[a/x]`.

It is sound exactly in the models where the instructions annotated pure are
value maps (`PureBeta.seedDenotes`); no compiled equivalence or validity is
involved.
-/

@[expose] public section

universe u v w

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.PureBeta

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {ε : Type w} [HasEff Φ ε]

/-- Substitute a typed pure operand bound by `let` into the region body. -/
inductive Step (pe : ε) : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop where
  | beta {Γ : VCtx τ} {L : LCtx τ} {a : Tm Φ} {A : τ} {body : Region Φ}
      (hp : Tm.Pure pe a) (ha : Tm.HasType Γ a A) (hb : HasType (A :: Γ) body L) :
      Step pe Γ (.let₁ a body) (body.substVars (Tm.singleSubst a)) L

/-- The contextual closure of the Paper equations and pure β. -/
abbrev Eqv (pe : ε) := Extension.Eqv (Step (τ := τ) (Φ := Φ) pe)

end Silmaril.Isotope.LambdaSSA.Region.Paper.PureBeta
