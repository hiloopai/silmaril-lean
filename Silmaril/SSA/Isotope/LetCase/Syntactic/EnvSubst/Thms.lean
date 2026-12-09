module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.EnvSubst.Defs
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.EnvSubst

/-! # Typed pure environment substitution

`substAll ρ σ` substitutes a whole environment, free names and bound indices
together, possibly into terms over another name universe. This file states
its algebra and its typed transport:

- `substAll_substAll`: two environment substitutions compose to one;
  `substAll_id` and `substAll_fv` identify the identity and bound
  substitution; `substAll_bsubst` and `substAll_instantiate` commute it with
  bound substitution and instantiation.
- `pure_substAll` and `core_substAll`: pure replacements preserve purity and
  every core axiom instance (pure-let beta included).
- `equiv_substAll`: a `PureEnvSubst` preserves exact LetCase equivalence,
  from any free context `Γ` to any free context `Γ'`.
- `refinement_substAll`: it preserves directed refinement whenever the
  primitive theory is mapped into the target theory along every
  `PureEnvSubst` (`refinement_substAll_typed`: only typed instances need
  mapping); `abortSequence_substAll` and `abortEquiv_substAll` are the
  instance for LetCase abort sequencing.

The source and target name universes are independent, so this transports
equations between closed one-variable syntax and open syntax in both
directions.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless
  (HasType Tm Pure CoreAxiom Refinement TypedRelation AbortSequence AbortEquiv)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε) {ν ν' ν'' : Type}

/-! ## Substitution algebra -/

/-- **Composition of environment substitutions.** -/
theorem substAll_substAll {n m k : Nat} (ρ' : ν' → Tm ν'' Φ k) (σ' : Fin m → Tm ν'' Φ k)
    (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m) (t : Tm ν Φ n) :
    substAll ρ' σ' (substAll ρ σ t) =
      substAll (fun x => substAll ρ' σ' (ρ x)) (fun i => substAll ρ' σ' (σ i)) t :=
  EnvSubstProofs.substAll_substAll t ρ' σ' ρ σ

/-- Bound substitution is environment substitution fixing every name. -/
theorem substAll_fv {n m : Nat} (θ : Fin n → Tm ν Φ m) (t : Tm ν Φ n) :
    substAll Tm.fv θ t = Tm.bsubst θ t :=
  EnvSubstProofs.substAll_fv t θ

/-- The identity environment substitution. -/
theorem substAll_id {n : Nat} (t : Tm ν Φ n) : substAll Tm.fv Tm.bv t = t :=
  EnvSubstProofs.substAll_id t

/-- Environment substitution after a bound substitution. -/
theorem substAll_bsubst {n m k : Nat} (ρ : ν → Tm ν' Φ k) (σ : Fin m → Tm ν' Φ k)
    (θ : Fin n → Tm ν Φ m) (t : Tm ν Φ n) :
    substAll ρ σ (Tm.bsubst θ t) = substAll ρ (fun i => substAll ρ σ (θ i)) t :=
  EnvSubstProofs.substAll_bsubst ρ σ θ t

/-- Environment substitution commutes with instantiation. -/
theorem substAll_instantiate {n m : Nat} (ρ : ν → Tm ν' Φ m) (σ : Fin n → Tm ν' Φ m)
    (b : Tm ν Φ (n + 1)) (a : Tm ν Φ n) :
    substAll ρ σ (Tm.instantiate b a) =
      Tm.instantiate (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) b) (substAll ρ σ a) :=
  EnvSubstProofs.substAll_instantiate ρ σ b a

/-! ## Purity and the core axioms -/

/-- Pure replacements preserve purity. -/
theorem pure_substAll {n m : Nat} {t : Tm ν Φ n} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (h : Pure pe t) (hρ : ∀ x, Pure pe (ρ x)) (hσ : ∀ i, Pure pe (σ i)) :
    Pure pe (substAll ρ σ t) :=
  EnvSubstProofs.pure_substAll pe h hρ hσ

/-- Pure replacements preserve every core axiom instance. -/
theorem core_substAll {n m : Nat} {a b : Tm ν Φ n} {ρ : ν → Tm ν' Φ m}
    {σ : Fin n → Tm ν' Φ m} (h : CoreAxiom pe a b) (hρ : ∀ x, Pure pe (ρ x))
    (hσ : ∀ i, Pure pe (σ i)) :
    CoreAxiom pe (substAll ρ σ a) (substAll ρ σ b) :=
  EnvSubstProofs.core_substAll pe h hρ hσ

/-! ## Typed transport -/

variable [DecidableEq ν] [DecidableEq ν']

/-- Extend a typed pure environment substitution beneath a binder. -/
theorem PureEnvSubst.up {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (s : PureEnvSubst pe Γ Γ' β δ ρ σ) (A : τ) :
    PureEnvSubst pe Γ Γ' (β.snoc A) (δ.snoc A) (fun x => Tm.lift (ρ x)) (Tm.upSub σ) :=
  EnvSubstProofs.envSubst_up pe s A

/-- A typed environment substitution preserves typing. -/
theorem PureEnvSubst.hasType {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (s : PureEnvSubst pe Γ Γ' β δ ρ σ) {t : Tm ν Φ n} {A : τ} (ht : HasType Φ Γ β t A) :
    HasType Φ Γ' δ (substAll ρ σ t) A :=
  EnvSubstProofs.envSubst_hasType pe s ht

/-- **Typed pure environment substitution preserves exact equivalence.** -/
theorem equiv_substAll {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (h : Eqv pe Γ β a b A) (s : PureEnvSubst pe Γ Γ' β δ ρ σ) :
    Eqv pe Γ' δ (substAll ρ σ a) (substAll ρ σ b) A :=
  EnvSubstProofs.equiv_substAll pe h s

/-- **Typed pure environment substitution preserves directed refinement**,
provided every primitive instance is mapped to a target primitive instance. -/
theorem refinement_substAll {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {R : TypedRelation ν Φ τ}
    {R' : TypedRelation ν' Φ τ}
    (hR : ∀ {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ}
      {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      PureEnvSubst pe Γ Γ' β δ ρ σ → R β a b A → R' δ (substAll ρ σ a) (substAll ρ σ b) A)
    {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ}
    {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (h : Refinement pe Γ R β a b A) (s : PureEnvSubst pe Γ Γ' β δ ρ σ) :
    Refinement pe Γ' R' δ (substAll ρ σ a) (substAll ρ σ b) A :=
  EnvSubstProofs.refinement_substAll pe hR h s

/-- The same, when only the well-typed primitive instances are mapped. -/
theorem refinement_substAll_typed {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {R : TypedRelation ν Φ τ}
    {R' : TypedRelation ν' Φ τ}
    (hR : ∀ {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ}
      {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      PureEnvSubst pe Γ Γ' β δ ρ σ → R β a b A → HasType Φ Γ β a A → HasType Φ Γ β b A →
        R' δ (substAll ρ σ a) (substAll ρ σ b) A)
    {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ}
    {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (h : Refinement pe Γ R β a b A) (s : PureEnvSubst pe Γ Γ' β δ ρ σ) :
    Refinement pe Γ' R' δ (substAll ρ σ a) (substAll ρ σ b) A :=
  EnvSubstProofs.refinement_substAll_typed pe hR h s

/-- Abort sequencing is stable under typed pure environment substitution. -/
theorem abortSequence_substAll {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (s : PureEnvSubst pe Γ Γ' β δ ρ σ) (h : AbortSequence Γ β a b A) :
    AbortSequence Γ' δ (substAll ρ σ a) (substAll ρ σ b) A :=
  EnvSubstProofs.abortSequence_substAll pe s h

/-- **Typed pure environment substitution preserves repaired equivalence.** -/
theorem abortEquiv_substAll {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {a b : Tm ν Φ n} {A : τ} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m}
    (h : AbortEquiv pe Γ β a b A) (s : PureEnvSubst pe Γ Γ' β δ ρ σ) :
    AbortEquiv pe Γ' δ (substAll ρ σ a) (substAll ρ σ b) A :=
  refinement_substAll pe (fun s h => abortSequence_substAll pe s h) h s

end Silmaril.Isotope.LetCase.Syntactic
