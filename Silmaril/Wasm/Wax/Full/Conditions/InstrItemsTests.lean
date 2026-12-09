module

import Silmaril.Wasm.Wax.Full.Conditions.InstrItems
meta import Silmaril.Wasm.Wax.Full.Conditions.InstrItems

/-! Regressions for the total `instrItems`: the equations, and its output against the
former `partial` definition (kept verbatim here as `reference`) on nested `#[if]`s
under `tryCatch` arms, `match_` arms, `try_` catches and plain operands. -/

namespace Silmaril.Wasm.Wax.Full.Conditions.InstrItemsTests

open Silmaril.Wasm.Wax.Full

/-- The visitor as it was before it was made total. -/
private partial def reference (i : Instr Loc) : List Item :=
  match i with
  | .mk (.ifAnnotation c th el) loc _ =>
    [.cond loc c (th.desc.flatMap reference) (el.map (·.desc.flatMap reference))]
  | .mk d _ _ => (instrChildren d).flatMap reference

private def at_ (n : Nat) (d : InstrDesc Loc) : Instr Loc := .mk d ⟨n, n + 1⟩ {}
private def blk (is : List (Instr Loc)) : Located (List (Instr Loc)) := .noLoc is
private def cond : Cond := .var (.noLoc "x")
private def ifA (n : Nat) (th : List (Instr Loc)) (el : Option (List (Instr Loc))) :
    Instr Loc :=
  at_ n (.ifAnnotation cond (blk th) (el.map blk))
private def ft : FuncType := { params := [], results := [] }

/-- `#[if]`s at depth: in a `tryCatch` block and arms, in `match_` arms and default,
in `try_` catches, inside a `call` operand list, and nested in each other. -/
private def sample : Instr Loc :=
  at_ 0 (.sequence [
    at_ 1 (.tryCatch none ft (blk [ifA 2 [] none])
      [.mk (some (.noLoc "t")) false [] (blk [ifA 3 [ifA 4 [] (some [])] none]),
       .mk none true [] (blk [ifA 5 [] (some [ifA 6 [] none])])]),
    at_ 7 (.match_ (ifA 8 [] none)
      [(.matchNull, blk [ifA 9 [] none]), (.matchNull, blk [at_ 10 .nop])]
      (blk [ifA 11 [] none])),
    at_ 12 (.try_ none ft (blk []) [(.noLoc "e", blk [ifA 13 [] none])]
      (some (blk [ifA 14 [] none]))),
    at_ 15 (.call (at_ 16 .nop) [ifA 17 [] none, at_ 18 (.unOp (.noLoc .neg) (ifA 19 [] none))])])

-- The keys, in order, and every branch with its polarity, match the former definition.
#guard branches (instrItems sample) == branches (reference sample)
#guard direct (instrItems sample) == direct (reference sample)
#guard (branches (instrItems sample)).map (·.1.start) ==
  [2, 3, 4, 4, 5, 5, 6, 8, 9, 11, 13, 14, 17, 19]
#guard (instrItems (at_ 0 .nop)).isEmpty

-- The equations unfold one level in source form.
example : instrItems (at_ 0 (.sequence [ifA 1 [] none])) =
    [ifA 1 [] none].flatMap instrItems :=
  instrItems_mk _ _ _ (by intro _ _ _ h; cases h)

example : instrItems (ifA 1 [] none) = [.cond ⟨1, 2⟩ cond [] none] := by
  simp [ifA, at_, blk, Located.noLoc, instrItems_ifAnnotation]

end Silmaril.Wasm.Wax.Full.Conditions.InstrItemsTests
