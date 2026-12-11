module

public import Silmaril.Logic.Lem.Library.Strings.PairDisplay.Defs
import all Silmaril.Logic.Lem.Library.Strings.PairDisplay.Defs

/-! # Recover both method arguments in the original pair instance -/

namespace Silmaril.Logic.Lem.Library.Strings.PairDisplay.Proofs
open Core Shallow Scalar
set_option maxRecDepth 40000
attribute [local irreducible] linked Source.before Source.append display stringBool boolString
variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

variable (δ : TyEnv 2) (g : (δ 0).carrier → Bytes) (h : (δ 1).carrier → Bytes)
variable (x : (δ 0).carrier) (y : (δ 1).carrier)

-- Emit fixed punctuation directly, leaving only the two variable appends.
private def raw (a b : Bytes) : Bytes :=
  40 :: Source.append t on a (44 :: 32 :: Source.append t on b [41])

private theorem raw_eq (a b : Bytes) : raw t on a b = format a b := by
  simp [raw, Source.append_eq, format, List.append_assoc]

private theorem read : (display t on).apply δ g h (x, y) = raw t on (g x) (h y) := by
  rcases on with rfl | rfl <;> lem_rfl

public theorem display_eq : (display t on).apply δ g h (x, y) = format (g x) (h y) :=
  (read t on δ g h x y).trans (raw_eq t on _ _)

variable (s : Bytes) (b : Bool)

private theorem read₁ : (stringBool t on).apply Fin.elim0 (s, b) =
    raw t on (34 :: Source.append t on s [34]) (boolText b) := by
  rcases on with rfl | rfl <;> lem_rfl

private theorem read₂ : (boolString t on).apply Fin.elim0 (b, s) =
    raw t on (boolText b) (34 :: Source.append t on s [34]) := by
  rcases on with rfl | rfl <;> lem_rfl

public theorem stringBool_eq : (stringBool t on).apply Fin.elim0 (s, b) =
    format (34 :: (s ++ [34])) (boolText b) := by
  rw [read₁, raw_eq, Source.append_eq]

public theorem boolString_eq : (boolString t on).apply Fin.elim0 (b, s) =
    format (boolText b) (34 :: (s ++ [34])) := by
  rw [read₂, raw_eq, Source.append_eq]

public theorem stringBool_realized : stringBoolSpec.Realized (linked t on).development.world.frame := by
  have k : (stringBool t on).key = stringBoolSpec.key := by rcases on with rfl | rfl <;> lem_rfl
  exact (Numbers.Op.realized_iff (e := stringBoolSpec) (stringBool t on) k).mpr
    (funext fun p => stringBool_eq t on p.1 p.2)

public theorem boolString_realized : boolStringSpec.Realized (linked t on).development.world.frame := by
  have k : (boolString t on).key = boolStringSpec.key := by rcases on with rfl | rfl <;> lem_rfl
  exact (Numbers.Op.realized_iff (e := boolStringSpec) (boolString t on) k).mpr
    (funext fun p => boolString_eq t on p.2 p.1)

public theorem stringBool_injective : Function.Injective ((stringBool t on).apply Fin.elim0) := by
  change @Function.Injective (Bytes × Bool) Bytes _
  rintro ⟨xs, a⟩ ⟨ys, b⟩ eq
  have h : @Eq Bytes _ _ := (stringBool_eq t on xs a).symm.trans (eq.trans (stringBool_eq t on ys b))
  have rev := congrArg List.reverse h
  cases a <;> cases b <;> simp [format, boolText, List.reverse_append] at rev
  all_goals subst ys; rfl

public theorem boolString_injective : Function.Injective ((boolString t on).apply Fin.elim0) := by
  change @Function.Injective (Bool × Bytes) Bytes _
  rintro ⟨a, xs⟩ ⟨b, ys⟩ eq
  have h : @Eq Bytes _ _ := (boolString_eq t on xs a).symm.trans (eq.trans (boolString_eq t on ys b))
  cases a <;> cases b <;> simp [format, boolText] at h
  all_goals subst ys; rfl

public theorem disjoint (p : Bytes × Bool) (q : Bool × Bytes) :
    (stringBool t on).apply Fin.elim0 p ≠ (boolString t on).apply Fin.elim0 q := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨b, y⟩
  intro eq
  have h : @Eq Bytes _ _ := (stringBool_eq t on x a).symm.trans (eq.trans (boolString_eq t on y b))
  cases b <;> simp [format, boolText] at h

end Silmaril.Logic.Lem.Library.Strings.PairDisplay.Proofs
