module

public import Silmaril.Wasm.Binaryen.Toolkit.WatParse
import all Init.Data.String.Defs

/-! # The canonical sequence parser's direct `return_call` arm

`parseInstructionsFuel?` reads `return_call N` as `.returnCall N`, which is exactly what the
canonical builder prints for a direct tail call (`[K "return_call", N]`). Like `call`, the arm is
not gated by `CanonicalPolicy`, so the legacy policy `{}` reads it too. The indirect forms keep
their `indirectCalls` gate.

**The new equation** (`parseInstructionsFuel_returnCall`). On `return_call :: arg :: rest`, the
parser reads `arg` as an index `x`, then returns `.returnCall x` followed by its parse of `rest`,
at one less fuel.

**What changed, precisely.** The arm is a new equation of the `match`. It sits before the two
generic keyword arms, and every other arm is textually unchanged. At any single step, a
sequence that is not headed by the atom `return_call` followed by at least one item takes the
same arm as before. Such a `return_call`-headed sequence used to reach only the generic arms, and
both returned `none`:
* `parseMemoryOp? "return_call" …` is `none` (`parseMemoryOp_returnCall`);
* `parseNullary? "return_call"` is `none` (`parseNullary_returnCall`).

A bare `return_call` with nothing after it still reaches the generic nullary arm and fails
(`parseInstructionsFuel_returnCall_alone`).

The parser is recursive, so the step where this matters need not be the first. It can be the
tail after earlier instructions, or a `block`/`loop`/`if` body. An input that starts with a
different instruction, and used to fail only at a `return_call` step, can therefore now succeed.

Earlier successes are preserved. No arm recovers from a failed recursive call: every call is
bound in `Option`'s `do`, so its failure fails the whole parse. A successful old parse therefore
never reached a `return_call`-headed step with an argument, since every such step failed, and it
takes the same arms now. This is a code-review argument from the definition's text plus the two
lemmas above. It is not a Lean theorem relating an old and a new function.

**The fallback is unchanged.** `parseSupported?` still tries `parseCanonicalWith? .extended`
first and otherwise `Source.module?`, which this change does not touch. Inputs on which the fast
path still fails reach the same fallback as before.

**Separate guarantee: the reprint guard.** `parseCanonicalWith?` returns `m` only when
`moduleSyntax? m` reprints exactly the input tree. So every canonical success, old or new, is
sound by construction. The guard says nothing about which inputs succeed, so it is not a
compatibility claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat

open Silmaril.Formats.SExpEncoding

/-- **The direct `return_call` arm.** -/
theorem parseInstructionsFuel_returnCall (fuel : Nat) (arg : SExp) (rest : List SExp)
    (p : CanonicalPolicy) :
    parseInstructionsFuel? (fuel + 1) (.atom (.sym "return_call") :: arg :: rest) p =
      (parseIndex? arg).bind fun x =>
        (parseInstructionsFuel? fuel rest p).map (.returnCall x :: ·) := by
  simp [parseInstructionsFuel?, Option.map_eq_bind]

/-- `return_call` is no memory operator. -/
theorem parseMemoryOp_returnCall (a b c : SExp) : parseMemoryOp? "return_call" a b c = none := by
  have h : Text.Core.memOps.find? (fun e => e.1 == "return_call") = none := by decide
  simp [parseMemoryOp?, h]

/-- `return_call` is not decoded as a nullary instruction. -/
theorem parseNullary_returnCall : parseNullary? "return_call" = none := by
  have h : (parseNullary? "return_call").isNone = true := by decide +kernel
  simpa using h

/-- **A bare `return_call` still fails**: with no argument, it reaches the generic nullary arm. -/
theorem parseInstructionsFuel_returnCall_alone (fuel : Nat) (p : CanonicalPolicy) :
    parseInstructionsFuel? (fuel + 1) [.atom (.sym "return_call")] p = none := by
  simp [parseInstructionsFuel?, parseNullary_returnCall]

end Silmaril.Wasm.Binaryen.Toolkit.Wat
