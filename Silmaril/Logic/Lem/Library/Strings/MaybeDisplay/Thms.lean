module

public import Silmaril.Logic.Lem.Library.Strings.MaybeDisplay.Defs
public import Silmaril.Logic.HOL4.FromLem.Family.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Equations
import Silmaril.Proofs.Logic.Lem.Library.Strings.MaybeDisplay

/-! # The linked option dictionary on both prover selections -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.MaybeDisplay
open Core HOL4.FromLem
attribute [local irreducible] linked display client
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
variable (δ : TyEnv 1) (g : (δ 0).carrier → Bytes)

/-- The original formatter on the exhaustive option view. -/
theorem display_eq (x : Option (δ 0).carrier) :
    (display t on).apply δ g (pack δ x) = format g x :=
  Proofs.display_eq t on δ g x

theorem client_eq : (client t on).apply δ = formatted δ :=
  Proofs.client_eq t on δ

theorem agreement : (client .hol (.inl rfl)).apply δ = (client .isabelle (.inr rfl)).apply δ :=
  (client_eq .hol _ δ).trans (client_eq .isabelle _ δ).symm

variable (test : Term (world t on).frag Fin.elim0 (.arr clientScheme.body .bool))

theorem hol4_iff (V : Family.Supply) :
    letI := D
    Family.family.holds (model t on) (Family.sentence V (observe t on test)) ↔
      ∀ (δ : TyEnv 1) (ρ : Env δ Fin.elim0), test.eval (model t on).terms δ ρ (formatted δ) = true :=
  (Family.sat_iff ..).trans (Proofs.observe_iff t on test)

theorem isabelle_iff :
    letI := D
    (ToIsabelle.translate (observe t on test)).holds (ToIsabelle.expand (model t on)) ↔
      ∀ (δ : TyEnv 1) (ρ : Env δ Fin.elim0), test.eval (model t on).terms δ ρ (formatted δ) = true := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand]
  exact Proofs.observe_iff t on test

/-- The two element types and their printers may differ. -/
theorem format_eq_iff {α β : Type} (f : α → Bytes) (v : β → Bytes)
    (x : Option α) (y : Option β) :
    format f x = format v y ↔ x.map f = y.map v := by
  cases x <;> cases y <;> simp [format, justPrefix, nothingText]

/-- The wrappers introduce no collisions, even across different selections. -/
theorem compare_iff (u : Surface.Target) (hu : u = .hol ∨ u = .isabelle)
    (ε : TyEnv 1) (v : (ε 0).carrier → Bytes) (x : Option (δ 0).carrier) (y : Option (ε 0).carrier) :
    (display t on).apply δ g (pack δ x) = (display u hu).apply ε v (pack ε y) ↔
      x.map g = y.map v := by
  rw [display_eq, display_eq]
  exact format_eq_iff g v x y

end Silmaril.Logic.Lem.Library.Strings.MaybeDisplay
