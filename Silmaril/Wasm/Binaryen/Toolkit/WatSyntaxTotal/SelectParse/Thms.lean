module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
import all Init.Data.String.Defs

/-! # The canonical sequence parser's untyped `select` arm

`parseInstructionsFuel?` reads the keyword `select` as the untyped `.select none`, which is
exactly what the canonical builder prints for it (`[K "select"]`).

**The new equation** (`parseInstructionsFuel_select`). On `select :: rest`, the parser returns
`.select none` followed by its parse of `rest`, at one less fuel.

**What changed, precisely.** The arm is a new equation of the `match`. It sits before the two
generic keyword arms, and every other arm is textually unchanged. An input whose head is not the
atom `select` therefore takes the same arm as before. An input headed by `select` used to reach
only the generic arms, and both returned `none`:
* `parseMemoryOp? "select" …` is `none` (`parseMemoryOp_select`): `select` is no memory
  operator;
* `parseNullary? "select"` is `none` (`parseNullary_select`).

So the change turns failures into successes only on `select`-headed sequences, and changes no
earlier success. That is an argument from the definition's text plus these two lemmas, not a
proved equivalence with the old function, which no longer exists.

**Typed `select` is not covered** (`parseInstructionsFuel_typedSelect`). On
`select (result …) :: rest`, the `(result …)` list goes to the structured parser, which rejects
it. A typed `select` therefore still makes the canonical parse fail, and `parseSupported?` goes
on to its `Source.module?` fallback.

`parseCanonicalWith?`'s reprint guard keeps every canonical success sound by construction: it
returns `m` only when `moduleSyntax? m` reprints exactly the input tree. That guard is about
soundness only. It is not a compatibility claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat

open Silmaril.Formats.SExpEncoding

/-- **The untyped `select` arm.** -/
theorem parseInstructionsFuel_select (fuel : Nat) (rest : List SExp) (p : CanonicalPolicy) :
    parseInstructionsFuel? (fuel + 1) (.atom (.sym "select") :: rest) p =
      (parseInstructionsFuel? fuel rest p).map (.select none :: ·) := by
  simp [parseInstructionsFuel?, Option.map_eq_bind]

/-- `select` is no memory operator. -/
theorem parseMemoryOp_select (a b c : SExp) : parseMemoryOp? "select" a b c = none := by
  have h : Text.Core.memOps.find? (fun e => e.1 == "select") = none := by decide
  simp [parseMemoryOp?, h]

/-- `select` is not decoded as a nullary instruction. -/
theorem parseNullary_select : parseNullary? "select" = none := by
  have h : (parseNullary? "select").isNone = true := by decide +kernel
  simpa using h

/-- **Typed `select` still fails** in the canonical sequence parser. -/
theorem parseInstructionsFuel_typedSelect (fuel : Nat) (ts rest : List SExp)
    (p : CanonicalPolicy) :
    parseInstructionsFuel? (fuel + 1)
      (.atom (.sym "select") :: listOf (.atom (.sym "result") :: ts) :: rest) p = none := by
  rw [parseInstructionsFuel_select]
  cases fuel with
  | zero => simp [parseInstructionsFuel?]
  | succ g =>
    cases g with
    | zero => simp [parseInstructionsFuel?, parseStructuredFuel?]
    | succ k => simp [parseInstructionsFuel?, parseStructuredFuel?, toList?]

end Silmaril.Wasm.Binaryen.Toolkit.Wat
