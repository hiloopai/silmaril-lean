# Stack types for dictionary Forth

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

## Examples and checks

The [examples](Examples/Thms.lean) use a heterogeneous flag/number
alphabet and an overloaded duplication primitive. Both branch cases
succeed. A missing flag underflows in the untyped machine. A
well-typed recursive loop exhausts every budget from every stack
and continuation. It has no finite expansion from the empty stack.

From the repository root, run

```sh
N=Silmaril.Calculi.Forth.Typed.Examples.Thms
lake build --wfail "+$N"
make check CHECK_TARGETS="+$N"
lake env leanchecker --fresh "$N"
```
