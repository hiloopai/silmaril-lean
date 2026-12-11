module

public import Silmaril.Logic.Lem.Library.Transform.Options.Defs
public import Silmaril.Logic.Lem.ToIsabelle.Equations
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
import Silmaril.Proofs.Logic.Lem.Library.Transform.Options

/-! # Equality of the actual Transform aliases in both prover translations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Transform.Options
open Core Elaboration Shallow
open HOL4.FromLem

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

theorem none_eq (δ : TyEnv 1) : (noneValue t on).apply δ = (nothing t on).apply δ :=
  Proofs.none_eq t on δ

theorem some_eq (δ : TyEnv 1) : (someValue t on).apply δ = (just t on).apply δ :=
  Proofs.some_eq t on δ

/-- The allocated type has exactly the two cases advertised by the
pattern declaration, for every interpretation of the payload. -/
theorem represents (δ : TyEnv 1) :
    ∃ e : Option (δ 0).carrier ≃ @Val _ (linked t on).prepared.types δ nullary.body,
      e none = (noneValue t on).apply δ ∧ ∀ x, e (some x) = (someValue t on).apply δ x :=
  Proofs.Native.represents t on δ

theorem none_ne_some (δ : TyEnv 1) (x : (δ 0).carrier) :
    (noneValue t on).apply δ ≠ (someValue t on).apply δ x := by
  obtain ⟨e, hn, hs⟩ := represents t on δ
  rw [← hn, ← hs]
  intro h; cases e.injective h

section

variable {target reg w fs} {a : Ty 1} {p q : Key} {b : Build target reg w fs}
  {n : Nat} (V : Family.Vocabulary n) (τ : Fin 1 → Ty n)
  (x : Value b p ⟨1, a⟩) (y : Value b q ⟨1, a⟩)

/-- Compare occurrences of the two linked globals at the same type
instance. Their original identities occupy separate target slots. -/
def comparisons : Prop :=
  let M : Interpretation b.world.frag := ⟨w.types, b.world.runtimeAt b.files.extension.types_eq⟩
  let l : Term b.world.frag Fin.elim0 (a.subst τ) := .global ⟨⟨1, a⟩, x.symbol, τ⟩
  let r : Term b.world.frag Fin.elim0 (a.subst τ) := .global ⟨⟨1, a⟩, y.symbol, τ⟩
  Family.family.holds M (HOL4.FromLem.Basic.comparison V l r) ∧
    ToIsabelle.family.holds M (ToIsabelle.comparison l r)

private theorem transfer (h : ∀ δ, x.apply δ = y.apply δ) : comparisons V τ x y := by
  refine ⟨(HOL4.FromLem.Basic.comparison_iff ..).mpr ?_, (ToIsabelle.comparison_iff ..).mpr ?_⟩
  all_goals intro δ _; exact congrArg (cast _) (h (fun i => @Ty.denote _ w.types δ (τ i)))

end

variable {n : Nat} (V : Family.Vocabulary n) (τ : Fin 1 → Ty n)

theorem none_targets : comparisons V τ (noneValue t on) (nothing t on) :=
  transfer V τ _ _ (none_eq t on)

theorem some_targets : comparisons V τ (someValue t on) (just t on) :=
  transfer V τ _ _ (some_eq t on)

end Silmaril.Logic.Lem.Library.Transform.Options
