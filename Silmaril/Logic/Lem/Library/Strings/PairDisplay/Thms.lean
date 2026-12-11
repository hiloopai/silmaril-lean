module

public import Silmaril.Logic.Lem.Library.Strings.PairDisplay.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.PairDisplay

/-! # Equations and uniqueness of mixed Boolean and string displays -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.PairDisplay
open Core
attribute [local irreducible] linked display stringBool boolString

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

/-- The two slots can have unrelated types and independent formatters. -/
theorem display_eq (δ : TyEnv 2) (g : (δ 0).carrier → Bytes) (h : (δ 1).carrier → Bytes)
    (x : (δ 0).carrier) (y : (δ 1).carrier) :
    (display t on).apply δ g h (x, y) = format (g x) (h y) :=
  Proofs.display_eq t on δ g h x y

theorem stringBool_eq (s : Bytes) (b : Bool) :
    (stringBool t on).apply Fin.elim0 (s, b) = format (34 :: (s ++ [34])) (boolText b) :=
  Proofs.stringBool_eq t on s b

theorem boolString_eq (b : Bool) (s : Bytes) :
    (boolString t on).apply Fin.elim0 (b, s) = format (boolText b) (34 :: (s ++ [34])) :=
  Proofs.boolString_eq t on s b

/-- Lookup and the assignment law for typed observations in the induced prover models. -/
theorem stringBool_realized : stringBoolSpec.Realized (linked t on).development.world.frame :=
  Proofs.stringBool_realized t on

theorem boolString_realized : boolStringSpec.Realized (linked t on).development.world.frame :=
  Proofs.boolString_realized t on

/-- No restriction on the string bytes, even quotes, commas and parentheses. -/
theorem stringBool_injective : Function.Injective ((stringBool t on).apply Fin.elim0) :=
  Proofs.stringBool_injective t on

theorem boolString_injective : Function.Injective ((boolString t on).apply Fin.elim0) :=
  Proofs.boolString_injective t on

/-- The byte after the opening parenthesis distinguishes the two orders. -/
theorem disjoint (p : Bytes × Bool) (q : Bool × Bytes) :
    (stringBool t on).apply Fin.elim0 p ≠ (boolString t on).apply Fin.elim0 q :=
  Proofs.disjoint t on p q

end Silmaril.Logic.Lem.Library.Strings.PairDisplay
