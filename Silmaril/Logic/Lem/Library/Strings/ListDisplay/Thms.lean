module

public import Silmaril.Logic.Lem.Library.Strings.ListDisplay.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.ListDisplay

/-! # Equations of the original list formatter and a Show collision -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.ListDisplay
open Core
attribute [local irreducible] linked aux display client

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)
variable (δ : TyEnv 1) (g : (δ 0).carrier → Bytes) (xs : List (δ 0).carrier)

/-- The semicolon and space separate elements even if a formatter returns no bytes. -/
theorem aux_eq : (aux t on).apply δ g xs = [59, 32].intercalate (xs.map g) :=
  Proofs.aux_eq t on δ g xs

theorem display_eq : (display t on).apply δ g xs =
    [91] ++ [59, 32].intercalate (xs.map g) ++ [93] :=
  Proofs.display_eq t on δ g xs

/-- Resolving Show at list string uses the two original dictionaries. -/
theorem client_eq (ys : List Bytes) : (client t on).apply Fin.elim0 ys = formatted ys :=
  Proofs.client_eq t on ys

/-- Supplies the linked symbol and interpretation for Numbers.Op.hol4_iff and isabelle_iff. -/
theorem realized : spec.Realized (linked t on).development.world.frame :=
  Proofs.realized t on

/-- No escaping protects the boundary between two quoted strings. -/
theorem collision (x y : Bytes) : (client t on).apply Fin.elim0 [x ++ [34, 59, 32, 34] ++ y] =
    (client t on).apply Fin.elim0 [x, y] :=
  Proofs.collision t on x y

theorem not_injective : ¬Function.Injective ((client t on).apply Fin.elim0) := by
  intro h
  have bad := congrArg List.length (h (collision t on [] []))
  cases bad

/-- With quote-free elements the display determines every element and its boundaries. -/
theorem eq_iff (xs ys : List Bytes) (hx : ∀ x ∈ xs, 34 ∉ x) (hy : ∀ y ∈ ys, 34 ∉ y) :
    (client t on).apply Fin.elim0 xs = (client t on).apply Fin.elim0 ys ↔ xs = ys := by
  rw [client_eq t on xs, client_eq t on ys]
  exact ⟨Proofs.formatted_inj xs ys hx hy, congrArg formatted⟩

end Silmaril.Logic.Lem.Library.Strings.ListDisplay
