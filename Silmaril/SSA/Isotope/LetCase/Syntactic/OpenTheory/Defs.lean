module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenReflection.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs

/-! # Primitive theories between closed and open syntax

The native order is indexed by a **closed** primitive theory
`R : TypedRelation Empty Φ τ` over one-variable terms. Open syntax over a
free context `Γ` needs a theory over names. There are two directions.

- **Pullback** (`OpenInstance pe R Γ`): a *well-typed* instance of `R` over a
  closed bound context `β₀` is read in `Γ` only through a *typed pure
  interpretation* of its bound variables, i.e. pure terms `σ i` over `Γ` and
  `β` of the exact types `β₀.get i`. The closed typing is recorded because it
  cannot be recovered from the substituted terms (`abort e` has every type),
  and models only satisfy typed instances. A closed axiom is never reflected into an open context
  any other way. `openTheory pe R Γ` adds LetCase abort sequencing in `Γ`.
- **Pushforward** (`PackedInstance Γ R'`): an open theory `R'` over names is
  encoded by packing each of its typed instances at the packed environment
  `ctxProd Γ × boundProd β`. The substitution closure of these packings is a
  closed theory, to which the pullback applies.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] {ν : Type} [DecidableEq ν]

/-- **Pullback**: the instances of a closed theory read in `Γ` through a typed
pure interpretation of their bound variables. -/
inductive OpenInstance (pe : ε) (R : TypedRelation Empty Φ τ) (Γ : Ctx ν τ) :
    TypedRelation ν Φ τ where
  | interp {k n : Nat} {β₀ : BoundCtx τ k} {β : BoundCtx τ n} {a b : Tm Empty Φ k} {A : τ}
      {σ : Fin k → Tm ν Φ n} :
      R β₀ a b A → HasType Φ (Ctx.nil : Ctx Empty τ) β₀ a A →
      HasType Φ (Ctx.nil : Ctx Empty τ) β₀ b A →
      (∀ i, HasType Φ Γ β (σ i) (β₀.get i)) → (∀ i, Pure pe (σ i)) →
      OpenInstance pe R Γ β (substAll (fun x => x.elim) σ a) (substAll (fun x => x.elim) σ b) A

/-- The open theory of a closed primitive theory: its typed pure
interpretations in `Γ`, together with LetCase abort sequencing in `Γ`. -/
def openTheory (pe : ε) (R : TypedRelation Empty Φ τ) (Γ : Ctx ν τ) : TypedRelation ν Φ τ :=
  fun β a b A => OpenInstance pe R Γ β a b A ∨ AbortSequence Γ β a b A

/-- **Pushforward**: the packings of the typed instances of an open theory. -/
inductive PackedInstance (Γ : Ctx ν τ) (R' : TypedRelation ν Φ τ) : TypedRelation Empty Φ τ where
  | pack {n : Nat} {β : BoundCtx τ n} {a b : Tm ν Φ n} {A : τ} :
      R' β a b A → HasType Φ Γ β a A → HasType Φ Γ β b A →
      PackedInstance Γ R' (.snoc .nil (product (ctxProd Γ) (boundProd β))) (pack Γ a) (pack Γ b) A

end Silmaril.Isotope.LetCase.Syntactic
