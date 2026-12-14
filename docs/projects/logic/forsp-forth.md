# Forsp and Forth

[Logic and proof systems](README.md#calculi-and-specification-languages) ·
[Forsp](../forsp/README.md) · [Forth](../forth/README.md) · [Lisp](../lisp/README.md)

Forsp executes a list of instructions on a stack. A nested list creates a
lexical closure. `$x` binds the top item, `^x` retrieves it, and `x` calls it
if callable. A tick quotes the next expanded object. Forth calls words in
a dictionary. Stacks are shown top first.

For interaction trees, program categories and the λRTL → λSSA → Forsp
compilers, see [Compositional Forsp semantics and normalization](forsp-semantics.md).

## Run Lisp and Forsp in Forsp

From the repository root, with [elan](https://github.com/leanprover/elan) and
the [pinned toolchain](../../../lean-toolchain), paste this into a shell.
The build covers all three shell blocks below.

```sh
lake build --wfail +Silmaril.Calculi.ForspLisp.Demo +Silmaril.Calculi.ForspMeta.Examples \
  +Silmaril.Calculi.ForspMeta.Text +Silmaril.Calculi.Forsp.Sharing.Text \
  +Silmaril.Calculi.ForspSyntax.Examples +Silmaril.Calculi.ForspCheck.Examples \
  +Silmaril.Calculi.Forth.Concrete.Defs

lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
meta import Silmaril.Calculi.ForspLisp.Demo
meta import Silmaril.Calculi.ForspMeta.Examples
meta import Silmaril.Calculi.ForspMeta.Text
meta import Silmaril.Calculi.ForspSyntax.Examples
open Silmaril.Calculi

section
open ForspLisp
#eval evalText Profiles.lists 206 Demo.factorial
#eval evalText Profiles.extended 206 Demo.factorial
#eval (ForspMeta.interpret Host.rules (Host.handler Profiles.extended) (Host.budget 11)
  (Host.start 11 (.list [.sym "+", .num 19, .num 23]))).bind Host.observe
end

open ForspMeta ForspSyntax.Examples
#eval match Demo.reference 10 "(6 7 * print)" with
  | .ok (some (.done st)) => some st.world.output
  | _ => none
#eval match Demo.bindingsOnly 10 "(6 7 * print)" with
  | .ok (some (.error e st)) => some (e, st.stack)
  | _ => none
#eval output (Text.run 500000 "(6 7 * print)")
#eval output (Text.run 20000000 (Text.source ++ "\n(42 print)"))
LEAN
```

1. **[Lisp in Forsp](../../../Silmaril/Calculi/ForspLisp/README.md).**
   With `list cons car cdr equal?`, [factorial of 5](../../../Silmaril/Calculi/ForspLisp/Demo.lean)
   returns a guest error (unbound `=`) inside `Except.ok`. Adding `+ - * =`
   gives `120`. The nested run of `(+ 19 23)` gives `42`.
   The [fixed Forsp source](../../../Silmaril/Calculi/ForspLisp/Source.lean)
   uses a custom dictionary. This Lisp has unbounded integers, proper lists,
   unary lexical closures, recursion, conditionals and pure primitives.
   [Direct](../../../Silmaril/Calculi/ForspLisp/Thms.lean) and
   [nested](../../../Silmaril/Calculi/ForspLisp/Composition.lean) observations
   agree exactly with bounded guest states, including errors and suspensions.
2. **[Forsp in Forsp](../../../Silmaril/Calculi/ForspMeta/README.md).**
   The reference guest prints `42`. With only `push pop`, it faults on `*`
   with stack `[7, 6]`. The bounded interpreter inspects a quoted configuration
   using data primitives. For any guest reply relation and sufficient host fuel,
   [`host_within_iff`](../../../Silmaril/Calculi/ForspMeta/Thms.lean)
   identifies exactly the bounded guest outcomes, including fault stores,
   labels and suspended frames. `interpret` uses a total deterministic handler.
   [`interpretAll`](../../../Silmaril/Calculi/ForspMeta/README.md#partial-and-nondeterministic-primitives)
   explores finite reply lists. A blocked path contributes no outcome.
   The [unbounded interpreter](forsp-semantics.md#follow-a-primitive-request)
   takes no guest budget and preserves the open interaction tree.
3. **[Standalone Forsp source](../../../Silmaril/Calculi/ForspMeta/Text.lean).**
   Both runs print `42`. The last feeds the interpreter its own source, then the
   guest. `Text.run` counts **host** steps and uses the reference dictionary.
   This independent demo has [tests](../../../Silmaril/Calculi/ForspMeta/Checks.lean)
   of selected successes and returns the host store. The interpreter proofs do
   not apply. Closures, allocation, faults and suspension points can differ.

For `n` guest transitions, sufficient host budgets are `16 + 167 * (n + 1)`
for Lisp and `13 + 134 * (n + 1)` for bounded Forsp. The nested Lisp run
composes these bounds. Work inside a primitive counts as atomic.

## Check a stack effect

```sh
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
import Silmaril.Calculi.Forth.Concrete.Defs
meta import Silmaril.Calculi.Forth.Concrete.Defs
meta import Silmaril.Calculi.ForspCheck.Examples
open Silmaril.Calculi
open ForspCheck

#eval fileShape "(($x ^x ^x *) $sq 6 sq)" [([0], .thunk Examples.one)]
#eval Examples.answer Examples.sq

#eval Forth.Concrete.interpret "dup *" 3 [6]
def square : Forth.Concrete.Program := ⟨[], [.prim (.stack .dup), .prim .mul]⟩
#guard (Forth.Concrete.parse "dup *").toOption == some square
example (x : Int) (s : List Int) : square.run 3 (x :: s) = some (.ok (x * x :: s)) := rfl
LEAN
```

Forsp's hint gives the first thunk one number as its entire input stack.
The checker returns a one-number shape. The certified denotation gives
`some 36`. Forth returns `.ok [36]`. The guard tests compilation of
`dup *`. Lean checks the stack effect of those instructions for **every**
integer and stack tail. To check Forth text before execution, use
[`Typed.Integer.expand` or `Typed.Integer.check`](../forth/dialects.md#check-integer-text).

## Compare literals and snapshot identity

```sh
lake env lean -DwarningAsError=true --stdin <<'LEAN'
module
meta import Silmaril.Calculi.ForspSyntax.Examples
meta import Silmaril.Calculi.Forsp.Sharing.Text
open Silmaril.Calculi.ForspSyntax
open Silmaril.Calculi.Forsp
#eval Examples.stack (Forth.runNumbers 8 "('012 012)")
#eval Examples.stack (Forth.runStrings 8 "('012 012)")
#eval Examples.output (runFile 9 "(env env eq print)")
#eval Examples.output ((Sharing.runFile 9 "(env env eq print)").map Sharing.Machine.result)
LEAN
```

The two Forth-style **Forsp** runners try lookup before numeral recognition.
Quotation bypasses recognition. `runNumbers` leaves 12 above the symbol
`012`. `runStrings` keeps both spellings as symbols and installs only
`push pop`.

`runNumbers` and `runFile` use the [17 reference primitives](../../../Silmaril/Calculi/Forsp/Reference.lean)
`push pop cons car cdr eq cswap tag read print stack env - * nand << >>`.
`runFile` reads symbols, signed decimal prefixes fitting `Int64`, nil and
pairs. Only `0` spells zero. Arithmetic wraps, shifts mask the count,
and I/O records objects.

For pairs and closures, `eq` tests allocation labels. The default `env`
and `stack` copy list spines, so the third example prints nil.
The [sharing profile](../../../Silmaril/Calculi/Forsp/Sharing/README.md)
tracks cell identity and prints `t`. Keep its allocation roots to resume.
[`run_sound`](../../../Silmaril/Calculi/Forsp/Sharing/Thms.lean) gives
forward refinement to a common reply relation. `run_ordinary` gives exact
agreement when neither reflective primitive is invoked within budget.
Local sharing laws assume valid labels and tickets. Global heap invariants are unproved.

The [pinned C evaluator](../../../Silmaril/Calculi/Forsp/README.md#sources)
exposes the existing lists. Its dictionary matches the 17 bindings with
`USE_LOWLEVEL=0`. Stock C adds five `ptr-*` words. Comparisons are finite
tests. The Lean proofs exclude pointer access, byte I/O, resource exhaustion
and C undefined behavior.

## Semantics and compiler theorems

In Forsp, a fault is terminal, a request without a reply is stuck, and
`.more` is resumable.
Divergence requires one infinite path. For total deterministic handlers it
is equivalent to suspension at **every** budget.

A **forward** simulation supplies a matching target run for a source run.
An **if and only if** (iff) theorem also recovers a source run from the
stated target observation.

| Guide | Public theorems and scope |
| --- | --- |
| [Forsp core](../../../Silmaril/Calculi/Forsp/README.md) | [Execution](../../../Silmaril/Calculi/Forsp/Thms.lean) separates symbols, literal data, primitives and world state. Replies continue, force, compute or fail. With decidable symbol equality, the pure runner agrees exactly with the handler graph. Storage and effect laws cover arrays, optional replies and external state. |
| [Reader profiles](forsp-syntax.md) | [File execution](../../../Silmaril/Calculi/ForspSyntax/Thms.lean) parses all objects, runs the first and supplies the rest to `read`. `runTyped` distinguishes strings, whole numerals and names, with reserved or ordinary `quote` and only `push pop`. Use `checkFile` for type checking. |
| [Stack types](forsp-typed.md) and [text checker](forsp-check.md) | [Acceptance](../../../Silmaril/Calculi/ForspCheck/Thms.lean) guarantees silent termination. [Ground results](../../../Silmaril/Calculi/ForspTyped/Thms.lean) agree exactly, functions by a logical relation. The monomorphic checker supports binding, arithmetic, numeric equality, pairs and conditional swap. It is incomplete and excludes recursion, I/O and dynamic evaluation. Separately, the [least fixed point](../../../Silmaril/Calculi/ForspTyped/Partial/Thms.lean) captures all possible finite outcomes of the general core. |
| [Changing alphabets and world](../../../Silmaril/Calculi/ForspMaps/README.md) | [Maps](../../../Silmaril/Calculi/ForspMaps/Thms.lean) require injective names, preserved quote and matching allocations. Reply preservation carries runs forward. Lifting every target reply gives source witnesses. Reflecting a particular source outcome also needs result injectivity. |
| [Forth](forth.md) | [Finite evaluation](../../../Silmaril/Calculi/Forth/Thms.lean) holds iff some budget yields the stack or fault. [Integer text](../../../Silmaril/Calculi/Forth/Concrete/Thms.lean) supports the nine stack words below, `+ - * / = < 0=`, colon definitions, `recurse` and conditionals. A [device dialect](../forth/dialects.md#run-a-buffered-device) adds a heap and buffered byte streams. No standard conformance claim. |
| [Forth word languages](forth-languages.md) | [Maps](../../../Silmaril/Calculi/Forth/Maps/Thms.lean) relate presentations. [Hiding explicit operations behind names](../../../Silmaril/Calculi/Forth/Languages/Thms.lean) preserves and reflects outcomes and divergence for raw and explicit code. In the [implementation lattice](../../../Silmaril/Calculi/Forth/Implementations/Thms.lean), fuel approximations treat faults and timeouts as refusal. |
| [Forth in Forsp](forth-forsp.md) | For a finite dictionary and matching lookup, primitives and flag test, the [custom profile](../../../Silmaril/Calculi/Forth/Embedding/Thms.lean) preserves and reflects results, faults and divergence. [Finite runs](../../../Silmaril/Calculi/Forth/Embedding/Bounds.lean) cost at most five target steps per source step. [Reference closures](../../../Silmaril/Calculi/Forth/Reference/Thms.lean) cover only literals and `dup drop swap over rot nip tuck 2dup 2drop`. Fault stores are discarded in both comparisons. |
| [Lambda and call-by-push-value](../../../Silmaril/Calculi/ForspCBPV/README.md) | [Forward simulation](../../../Silmaril/Calculi/ForspCBPV/Thms.lean) of weak call-by-value, call-by-name and recursive CBPV preserves success and divergence under the binding and binary-operation contract. |
| [Control flow](../compilers/forsp-control.md) | [Conditionals and λSSA](../../../Silmaril/Calculi/ForspControl/Thms.lean), [let calculi](../../../Silmaril/Calculi/ForspControl/Let/Thms.lean) and [λRTL](../../../Silmaril/Calculi/ForspControl/RTL/Thms.lean) give forward simulations of finite successes, preserving the final world under the primitive contract. [Reflection](forsp-semantics.md#compile-to-forsp) also holds for native λSSA and mutable λRTL joins and cyclic graphs. |
| [Wasm Core](../forsp-wasm.md) | [Accepted straight-line code](../../../Silmaril/Wasm/Execution/ForspWasm/Thms.lean) covers i32/i64 constants, binary operators and full-width read-only loads. A custom handler gives a stack or trap reachable in every Core profile. Normal-form equivalence requires deterministic, host-free Core. No validation, stores, tables or GC. |

The direct control compilers use the [let-to-λSSA bridge](../../../Silmaril/SSA/Isotope/Bridge/IterSSA/Thms.lean)
and the λRTL translations of [jumps](../../../Silmaril/SSA/LambdaRTL/StatefulSSA/Thms.lean)
and [loops](../../../Silmaril/SSA/LambdaRTL/StatefulSSA/Loop/Thms.lean).
Register overwrites are preserved. The direct compiler's `RTL.lexical_sound`
assumes `NoClobber` for the unversioned lexical reading.
