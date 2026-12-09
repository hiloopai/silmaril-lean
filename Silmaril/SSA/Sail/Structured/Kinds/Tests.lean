module

import Silmaril.SSA.Sail.Structured.Kinds.Thms

/-! # Regression cases for the printed table and application rules -/

namespace Silmaril.Sail.Structured.Kinds2017

example : initialKindEnv.length = 17 := by decide

example : ["unit", "bit", "string", "bool", "nat", "int",
    "uint8", "uint16", "uint32", "uint64"].all
    (fun n => checkKind (some : BaseKind → _) n []) := by decide

example : ["list", "reg", "register", "option"].all
    (fun n => checkKind some n [.type]) := by decide

example : checkKind some "atom" [.nat] := by decide
example : checkKind some "range" [.nat, .nat] := by decide
example : Kinded Eq "vector" [.nat, .nat, .order, .type] :=
  (checkKind_tags_iff _ _).mp (by decide)

-- Too few, too many, and the correct number in the wrong order.
example : checkKind some "vector" [.nat, .type] = false := by decide
example : checkKind some "range" [.nat, .nat, .nat] = false := by decide
example : ¬ Kinded Eq "vector" [.nat, .nat, .type, .order] := by
  rw [← checkKind_tags_iff]
  decide

example : checkKind some "register" [.effect] = false := by decide
example : signature "implicit" = none := by decide
example : signature "bitvector" = none := by decide

-- Slots for a numeric parameter and a type parameter. A missing slot
-- fails classification even if dropping it would give the expected arity.
private def paramKind (i : Nat) : Option BaseKind := [BaseKind.nat, .type][i]?

example : checkKind paramKind "atom" [0] := by decide
example : checkKind paramKind "atom" [1] = false := by decide
example : checkKind paramKind "atom" [0, 2] = false := by decide

end Silmaril.Sail.Structured.Kinds2017
