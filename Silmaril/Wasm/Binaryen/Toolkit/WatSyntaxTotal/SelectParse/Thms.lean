module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
import all Init.Data.String.Defs

/-! # The canonical sequence parser's untyped `select` arm

`parseInstructionsFuel?` reads the keyword `select` as the untyped `.select none`, which is
exactly what the canonical builder prints for it (`[K "select"]`).

**The new equation** (`parseInstructionsFuel_select`). On `select :: rest`, the parser returns
`.select none` followed by its parse of `rest`, at one less fuel.

**What changed, precisely.** The arm is a new equation of the `match`. It sits before the two
generic keyword arms, and every other arm is textually unchanged. At any single step, a
sequence whose head is not the atom `select` takes the same arm as before. A `select`-headed
sequence used to reach only the generic arms, and both returned `none`:
* `parseMemoryOp? "select" …` is `none` (`parseMemoryOp_select`): `select` is no memory
  operator;
* `parseNullary? "select"` is `none` (`parseNullary_select`).

The parser is recursive, so the step where this matters need not be the first. Any recursive
call, on the tail after earlier instructions or on a `block`/`loop`/`if` body, may now meet a
`select`-headed sequence. An input that starts with a different instruction, and used to fail
only at such a step, can therefore now succeed.

Earlier successes are preserved. No arm recovers from a failed recursive call: every call is
bound in `Option`'s `do`, so its failure fails the whole parse. A successful old parse therefore
never reached a `select`-headed step, since every such step failed, and it takes the same arms
now. This is a code-review argument from the definition's text plus the two lemmas above. It is
not a Lean theorem relating an old and a new function, since the old function no longer exists.

**Typed `select` is not covered** (`parseInstructionsFuel_typedSelect`). On
`select (result …) :: rest`, the `(result …)` list goes to the structured parser, which rejects
it. A typed `select` therefore still makes the canonical parse fail, and `parseSupported?` goes
on to its `Source.module?` fallback.

**Separate guarantee: the reprint guard.** `parseCanonicalWith?` returns `m` only when
`moduleSyntax? m` reprints exactly the input tree. So every canonical success, old or new, is
sound by construction. The guard says nothing about which inputs succeed, so it is not a
compatibility claim.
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
