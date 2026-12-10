module

public import Silmaril.Logic.Lem.Library.Strings.Concat.Defs
import Silmaril.Proofs.Logic.Lem.Library.Strings.Concat

/-! # Meanings of the two parsed concatenations on both prover selections -/

public section
namespace Silmaril.Logic.Lem.Library.Strings.Concat

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

/-- Empty input gives no bytes. Only the boundaries between inputs receive a separator. -/
theorem concat_eq (sep : Bytes) (xs : List Bytes) :
    concat t on sep xs = sep.intercalate xs :=
  Proofs.concat_eq t on sep xs

/-- The live fold body implements HOL4 CONCAT, also on the Isabelle selection. -/
theorem stringConcat_eq (xs : List Bytes) :
    stringConcat t on xs = xs.flatten :=
  Proofs.stringConcat_eq t on xs

theorem empty_separator (xs : List Bytes) :
    concat t on [] xs = stringConcat t on xs :=
  Proofs.empty_separator t on xs

/-- Joining two nonempty sequences adds exactly one separator at their boundary. -/
theorem boundary (sep x y : Bytes) (xs ys : List Bytes) :
    concat t on sep ((x :: xs) ++ y :: ys) =
      concat t on sep (x :: xs) ++ sep ++ concat t on sep (y :: ys) := by
  simp only [concat_eq]
  exact Proofs.boundary sep x y xs ys

/-- These include canonical lookup and the law at every assignment. Use
`Numbers.Op.hol4_iff` and `Numbers.Op.isabelle_iff` for typed observations. -/
theorem separated_realized :
    (separated (linked t on).prepared.types).Realized (linked t on).development.world.frame :=
  Proofs.separated_realized t on

theorem flat_realized :
    (flat (linked t on).prepared.types).Realized (linked t on).development.world.frame :=
  Proofs.flat_realized t on

/-- Dropping empty items would drop a separator. Both zero and the highest byte survive. -/
example : concat t on [0] [[255], [], [34]] = [255, 0, 0, 34] := by
  rw [concat_eq]
  rfl

end Silmaril.Logic.Lem.Library.Strings.Concat
