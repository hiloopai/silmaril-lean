# Stack types for dictionary Forth

[Forth project](../../../../docs/projects/forth/README.md) ·
[Typed institution](../TypedInstitution/README.md) ·
[Premonoidal interpretation](../Premonoidal/README.md)

A recursive word can be safe at every step and still run forever.
This library gives two typing judgments for the same
[Forth code and machine](../Defs.lean). Both account for literals,
primitives, named calls and branches. The dictionary is fixed during
execution. The head of the list is the top of the data stack. Saved
continuations form a separate return stack.

## Interface

Import [Defs](Defs.lean) for the judgments and [Thms](Thms.lean) for
the comparison with the actual machine. Names are relative to
`Silmaril.Calculi.Forth.Typed`.

* `Spec A P T` relates cells of type `A` to sorts in `T`, types every
  literal, selects the permitted flag sorts and assigns any number of
  input/output profiles to each primitive in `P`.
* A `Shape T` is a list of sorts. `Fits S i xs` relates the **whole**
  shape to a concrete stack. `Stack S i` packages a list with that proof.
* A `Profile` retains the chosen prefix effect and the common tail
  shape. Thus swap can have a profile for each pair of sorts. A branch
  removes a flag and requires both named calls to agree on the result
  shape of the remaining stack.
* [Right framing](Framing.lean) appends a tail shape to a derivation.
  This preserves types. Preservation of the *values* in that tail by
  an arbitrary primitive requires an additional semantic law.

## General recursive programs

`HasType S sig ws i o` is a Type-valued derivation for the original
instruction list `ws`. `sig` assigns each declared word one prefix
effect. `DictTyped S sig M.dict` verifies its actual body under the
entire signature table. This permits self and mutual recursion.
`DictTyped.resolve` frames the body at the call site.

[Ready](State.lean) types the data, current block and every saved
continuation. With a well-typed dictionary and `SafePrim S M`,
`progress` and `preservation` apply to each `Machine.step`.
`eval_safe` and `run_safe` exclude all faults and characterize the
shape on success. `SafePrim` requires success of each allowed primitive
on every input of its instantiated shape. Exhaustion of a single fuel
budget says nothing about termination.

## Finite programs and ordinary monads

`Finite S dict ws i o` carries a finite expansion of each call,
including both alternatives of a branch. Bodies must agree with
dictionary lookup. The original instruction list is retained as the
code index and recovered by `Finite.erase`. The expansion is local
to this program. Unused words may be cyclic. A sufficient global
criterion is [Ranked](Rank.lean). If every dependency of each declared
body has strictly smaller natural-number rank, `HasType.finite` gives
an expansion for every derivation under the well-typed dictionary.

`Finite.fold` takes a shape-indexed `Algebra` for identity, composition,
literals, primitive profiles and choice. A call uses the meaning of
its resolved body. [Finite.denote](Model.lean) specializes this fold to
`Stack S i → m (Stack S o)`. It needs only an ordinary monad. Only the
selected arm runs. A monad or primitive interpretation can itself
model failure or nontermination.

For a pure handler satisfying `Models M h`, `Finite.prepend` delivers
the denotation to an arbitrary suffix and saved frames.
`Finite.eval_iff` and `Finite.run_iff` equate the only possible
terminal outcome with the denotation and establish existence.
`Finite.total` constructs the pure handler from `SafePrim` and gives
success at every sufficiently large budget. The interpretation is
structural and executable.

## Effects, bounds and interaction trees

The [open machine](../Effects/README.md) lets a primitive inspect and
replace the data stack and world. It cannot change the dictionary or
return stack. Its independent step relation permits any number of
replies. The [typing contracts](Open/Defs.lean) separate three claims.

* `Open.Preserves` checks every permitted reply. Success must meet the
  output shape and live world invariant. A fault must meet a separate
  predicate on the fault and entire final store.
* `Open.Policy.safe` excludes faults and permits every live world.
* `Open.Enabled` requires at least one reply on each permitted input.
  A primitive with no replies satisfies preservation vacuously.

[Recursive safety](Open/Thms.lean) holds at every finite prefix under
dictionary typing and preservation. Enabling also excludes stuck
prefixes. The [tree and powerset results](Interpretation/Elgot.lean)
transfer these guarantees to the [shared denotation](../Denotation/README.md).
Neither condition excludes infinite recursion.

[Finite.cost](Bounds/Defs.lean) counts one step per literal or
primitive and two steps per call for entry and return. A branch costs
two steps plus the maximum cost of its two calls. Costs add under
sequencing. One more step halts the whole program. The bound counts
machine transitions. It does not measure time inside a primitive.

[Finite.bounded](Bounds/Thms.lean) bounds every path from a fitting
store under preservation. Enabling gives a terminal reply, and the
safe policy makes every such reply successful. `Finite.run_cost`
applies the bound to the original machine. No finite branching
assumption or global dictionary typing is needed.

## Comparing interpreters

[Finite.execute](Interpretation/Defs.lean) folds an expansion on raw
stores in an ordinary monad. Sequence forwards the successful store
and short-circuits on faults. It has a meaning even on malformed
inputs. The [ordinary monad theorems](Interpretation/Thms.lean) use
the monad laws.

| Theorem | Guarantee |
| --- | --- |
| `Finite.runM_eq_execute` | At every budget at least `cost + 1`, the bounded interpreter equals the fold with its reply tagged as terminal. Effects are included in this equality. |
| `Finite.execute_unique` | For fixed code, dictionary, test and raw handler, the computation is independent of the certificate and its sorts. |
| `Finite.execute_iff` | Given a possible-value observation `Effects.Support` exact for pure and bind, the fold returns precisely the finite outcomes of the independent machine. |
| `Finite.exec_iff_denote` | Given `Open.Encodes`, these outcomes on typed inputs are exactly the erased stacks and worlds of the typed fold in `StateT W m`. |

`Open.Encodes` requires the two handlers to agree at each primitive
profile, on every fitting stack and world. The typed fold threads the
world and leaves effects in the base monad. Its supported results
exclude language faults. A base monad can still yield no result.
`Finite.denote_returns` gives existence under enabling.

The optional [Elgot comparison](Interpretation/Elgot.lean) proves
`Finite.code_eq_execute` for any lawful complete Elgot interpretation.
`Finite.code_eq_lower` gives equality with the erased typed computation
under the handler law. `Finite.tree_eq_execute` gives equality of
open trees before choosing replies. Even on arbitrary inputs, no
reply relation can make a finite expansion diverge in the Forth
machine. A request may still block, and a handler can itself diverge.

## Checking concrete programs

The [generic checker](Check/Defs.lean) computes forward from a given
input shape. Supply a flag decision and a primitive selector returning
an instantiated profile. `Checker.check` uses the declared word
prefixes. `Checker.validate_sound` proves that a successful check of
the declaration table gives `DictTyped`. `Checker.expand` instead
checks both arms and recursively expands the actual dictionary.
Neither procedure claims complete inference. A primitive selector
may reject an instruction or choose only one of several profiles.

[Integer](Integer/Defs.lean) uses the existing
[batch compiler](../Concrete/Defs.lean) and offers two entry points.

| Entry point | Successful result |
| --- | --- |
| `Integer.expand text` | An `Expanded` certificate. Its `denote` runs on a typed input without machine fuel. |
| `Integer.check text decls` | A `Checked` certificate for a possibly recursive program and its declared word signatures. |

The input shape defaults to empty. A failed parse or check returns
`none`. Expansion defaults to a maximum nesting depth equal to the
number of compiled entries and accepts an explicit depth override.
The limit counts calls into dictionary bodies, including the private
blocks generated by `if`. It does not count linear instructions or
machine transitions. Expansion can duplicate shared bodies.

Recursive declarations are pairs of addresses and prefix effects.
All called addresses need signatures, including private branch
blocks. For the [factorial example](Examples/Programs.lean), address
0 and both arms at 1 and 2 each take and return one number. The
recursive call retains a second number in its tail. Duplicate or
missing declared addresses are rejected. Unused words need no
declaration. Name shadowing is resolved by the original compiler.

Literals have kind `num`. Addition, subtraction, multiplication and
comparisons take numbers. Comparisons yield `flag`, restricted to 0
and −1. Both sorts may control a branch. The checker uses the
machine's nine stack shuffles directly on sorts. There is no implicit
coercion from flag to number. Division is excluded even for a
nonzero literal divisor. These restrictions ensure primitive safety.

The [text theorems](Integer/Thms.lean) apply to the original
`Concrete.interpret` at every budget. A checked recursive program
can only time out or return a fitting stack. A finite expansion
eventually returns its exact denotation. `Expanded.interpret_iff`
characterizes successful runs in both directions. `check_sound` and
`expand_sound` accept just the projected output of the checker.
[Expanded.interpret_of_ge](Integer/Bounds.lean) gives the computable
budget `c.budget` for every fitting input. For example,
`: square dup * ; 7 6 square` returns `[36, 7]` at budget 7
and still times out at 6. The budget can overestimate a shorter branch.

## Examples and checks

The [examples](Examples/Thms.lean) use a heterogeneous flag/number
alphabet and an overloaded duplication primitive. Both branch cases
succeed. A missing flag underflows in the untyped machine. A
well-typed recursive loop exhausts every budget from every stack
and continuation. It has no finite expansion from the empty stack.

[Integer regressions](Examples/Check.lean) execute the text parser
and compare its factorial output to a kernel-checked dictionary,
typing derivation and execution yielding 120. They check branch
mismatches, short stacks, wrong sorts, missing assumptions,
shadowing, recursion and the expansion bound.

The [effect examples](Examples/Effects.lean) compare a metered
primitive with its stateful typed handler, distinguish an unanswered
request from divergence and show how a fault keeps its updated store
and skips the suffix.

From the repository root, run

```sh
N=Silmaril.Calculi.Forth.Typed.Examples
lake build --wfail "+$N.Effects" "+$N.Check"
make check CHECK_TARGETS="+$N.Effects +$N.Check"
lake env leanchecker --fresh "$N.Effects"
lake env leanchecker --fresh "$N.Check"
```
