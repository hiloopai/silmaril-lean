module

public import Silmaril.Calculi.Forth.Typed.Examples.Programs
public import Silmaril.Calculi.Forth.Typed.Integer.Bounds
meta import Silmaril.Calculi.Forth.Typed.Examples.Programs
meta import Silmaril.Calculi.Forth.Typed.Integer.Bounds

/-! # Executable expansion and recursive checking of integer Forth text -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Integer.Examples

theorem dictionary : DictTyped spec (signatures decls) factorial.machine.dict :=
  checker.validate_sound (by rfl)

theorem factorial_safe {fuel : Nat} {r : Outcome Int} (h : factorial.run fuel = some r) :
    Returns spec [.num] r :=
  run_safe dictionary (primitive_safe factorial) derivation empty h

example : factorial.run 128 = some (.ok [120]) := rfl

-- Run the actual batch parser, including its string library operations.
#guard (check fact decls).map Checked.program = some factorial
#guard answer square = some [36, 7]
#guard (expand square).map Expanded.budget = some 7
#guard Concrete.interpret square 6 = .timeout
#guard Concrete.interpret square 7 = .ok [36, 7]
#guard answer choose = some [1, -1]
#guard answer ": x 7 ; : y x ; : x 9 ; y x" = some [9, 7]
#guard answer "0 0= 4 swap" = some [-1, 4]
#guard (expand "0 0= 4 swap").map Expanded.output = some [.flag, .num]

#guard Concrete.interpret fact 128 = .ok [120]
#guard (expand fact).isNone
#guard (check ": loop recurse ; loop" [(0, ⟨[], []⟩)]).isSome
#guard (expand ": loop recurse ; loop").isNone

-- Insufficient stack, mismatched branch outputs, and wrong primitive sort.
#guard (expand "1 swap").isNone
#guard (expand ": f if 1 then ; 0 f").isNone
#guard (expand "0 0= 2 *").isNone

-- The safe profile excludes division even if the divisor happens to be nonzero.
#guard (expand "8 0 /").isNone
#guard (expand "8 2 /").isNone

-- Absent assumptions, bad contracts, duplicate addresses and unknown words.
#guard (check fact [(0, unary)]).isNone
#guard (check fact [(0, unary), (1, unary), (2, ⟨[.num], []⟩)]).isNone
#guard (check square [(0, unary), (0, unary)]).isNone
#guard (check square [(0, unary), (1, unary)]).isNone
#guard (expand "unknown").isNone
#guard (expand square [] (some 0)).isNone

end Silmaril.Calculi.Forth.Typed.Integer.Examples
