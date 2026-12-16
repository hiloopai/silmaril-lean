# Neel Krishnaswami’s SSA — vector replacement and C2

**Neel Krishnaswami** wrote *ssa-v2*, including the calculus, the nominal
semantics, the vector replacement rule and conjecture C2. The source pin
is `80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md),
[port guide](../../../docs/ssa/guides/ssa-krishnaswami.md) and
[one-name development](../../../docs/ssa/guides/ssa-heap-typicality.md).
The rule implementation, proofs and examples here are new Silmaril work.
The pinned Lean port is unchanged.

## Result

For two direct single-exit heap blocks whose precondition bounds the number
of owned cells, [`equation_iff`](Thms.lean) identifies validity in the
standard model with derivability in `Ref.Der (vectorSpecs N) (effects N)`.
**Any number of allocated names may survive on either side.**
The model, syntax, action specifications and effect algebra are the ones
used by `HeapTypicality`. Assertions may be arbitrary equivariant
predicates, with semantic entailment.

The [region-equation table](Rules/Defs.lean) has one constructor.
`Instance.replace` requires derivations in **the original calculus** of
the prefix and continuation typings from the written rule. It also
requires the nonblocking effect, a strictly exact input and a functional
post. It takes no program equivalence as a premise. [`instance_valid`
and `sound`](Rules/Thms.lean) prove validity of every entry and every
extended derivation. [`embed`](Embedding/Thms.lean) preserves every
original judgement. `conservative` proves the converse for block
equations in the one-live-name fragment. The new results do not assume
any new Lean axiom.

## Source correspondence and API

All names below are in `SSA.VectorTypicality`. Import
`Silmaril.SSA.VectorTypicality.Thms` for the library.

| Location in *ssa-v2* | Public API | Use |
| --- | --- | --- |
| `notes/lab-assertions.md` §§1.4, 4.10 | [`Fresh`](Names/Defs.lean), [`Post`, `specThen`](Defs.lean) | Bind an ordered list of distinct locations fresh for the environment. Use one exhale, successive `new` instructions and one inhale. |
| Same §4.10, `notes/lab-assertions-theory.md` §6.2, `lean/SSA/Ref/Replace.lean` | [`spec_out`](Semantics/Thms.lean), [`replace`](Replacement/Thms.lean), [`replace_then`](Continuation/Thms.lean), [`derive`](Rules/Thms.lean) | Compute the exact framed outcomes. Replace any total nonblocking prefix, even before a diverging continuation. Obtain a typed equation using the note’s continuation premise alone. |
| `lean/SSA/Nom/Restriction.lean`, `lean/SSA/Run/Names.lean` | [`live_card`, `representative`](Names/Thms.lean), [`select`](Selection/Thms.lean), [`graph`](Graph/Thms.lean) | Count private names modulo restriction and construct a functional post for all relevant exits. |
| `notes/lab-assertions.md` §6.4, C2 | [`normalize_to`, `normalizable_iff`](Normalize/Thms.lean), [`common_form`, `complete`, `equation_iff`](Thms.lean) | Normalize to a supplied or synthesized post. Compare bare heaps and derive an equation valid in every frame. |
| Same §6.4, C1 for fixed points-to | [`uniform_blocks`](Thms.lean) | Transfer real equations to the [fixed implementation class](../HeapTypicality/Defs.lean) using `HeapTypicality.typical`. |
| `notes/lab-assertions-ideas.md` §6.6 | [`allocations_iff`, `swap_allocations`, `fixed_vector_not_injective`](Examples/Thms.lean) | Check sharpness, exchange of two retained cells and ambiguity of a concrete representative. |

## Using the rule

* `Post.sat γ ys a` is the set of owned heaps at environment `γ`,
  ordered location parameters `ys` and return value `a`.
  `Functional` says each fixed `γ, ys` determines at most one pair
  of return value and heap. A fixed-arity post can be empty at other
  lengths. `hidden k` existentially hides a fresh length-`k` vector.
* `spec_out` works at **any** vector fresh for the environment and
  external frame. An impossible inhale has no exits. The prefix's
  totality rules out divergence and nonblocking supplies an exit.
  Strict exactness places the consumed heap’s support inside the
  environment. Nonblocking also bounds the names of each owned result.
  Parameters that clash with the frame can then be moved without
  changing the result. The two sides have the same nominal exits.
* `den_specThen` identifies the nested syntax with tree bind. Agreement
  includes faults, exits and possible divergence. `agree_then` needs
  no assumption on the continuation. `replace_then` uses its partial
  typing to obtain both triples of `Ref.EqReg`. For a derivation use
  `derive (.replace hc hnb hp hq hr)`. The effect of the prefix’s
  exit is `Fx.one`. No reality or determinism assumption is needed
  for replacement.
* For a real block, use `normalize_to` with a functional post if the
  parameters have known logical roles. The [two-cell example](Examples/Defs.lean)
  keeps the returned address in slot one even when allocated second.
  `normalize` instead constructs a semantic post. `live_of_le` uses
  the per-path allocation budget as a sufficient arity.
* `Live k n r P` counts the private names in the combined support of
  the result and final heap on the same runs as `LocalPost n`. This
  includes dangling pointers. [`necessary`](Replacement/Thms.lean)
  bounds **every** unframed exit of any agreeing region, even outside
  the block fragment. `allocations_iff k b` shows that a program
  returning unit and retaining `k` cells admits a functional
  `b`-binder form exactly when `k ≤ b`.

## Why selection matters

The singleton argument from `HeapTypicality` cannot be iterated directly.
For distinct `x, y`, restricting both names identifies `(x, y)` and
`(y, x)`. Even with a fixed binder set, the full graph of a deterministic
nominal outcome can therefore have multiple concrete witnesses.

`select` uses classical choice once per orbit of input environments,
then closes the chosen presentation under all finite permutations.
`names_in_env` proves that permutations acting alike on standard data
agree pointwise on its support. Matching the ordered vector fixes the
remaining support of the witness. This proves functionality.
Determinism supplies equality modulo restriction, so a permutation
fixing the environment carries the chosen witness to any actual exit.
The construction uses no order on names and gives no executable
normalization algorithm.

## Scope and checks

[`Block`](../HeapTypicality/Blocks/Defs.lean) permits pure lets,
pair destructuring, cases, abort, read, write, allocation, free and
jumps to the single exit. `complete` needs safety and the desired post
on the left and bare-heap outcome equality. It uses
`HeapTypicality.named_iff_bounded`'s naming condition on the input,
with no bound on external frames. `common_form` uses an exact input
and may take a smaller arity justified by the left block alone.

General C2 for unbounded owned heaps, arbitrary label terms and
multiple exits remains open here. So do elimination of the vector rule
from the original one-name calculus in general, a syntactic decision
procedure and a normal form using only real instructions. Replacement
is proved for the standard signature and heap. It uses strict exactness
even at arity zero. The note’s weaker precision-only variant at arity
zero is outside this result.

Krishnaswami cites Gordon Plotkin and John Power, *Notions of
Computation Determine Monads* (2002), and Sam Staton, *Completeness
for Algebraic Theories of Local State* (2010). These proofs use the
pinned SSA definitions and the public Silmaril library directly.

```sh
lake build --wfail +Silmaril.SSA.VectorTypicality.Thms +Silmaril.SSA.VectorTypicality.Examples.Thms
make check-source CHECK_TARGETS='+Silmaril.SSA.VectorTypicality.Thms +Silmaril.SSA.VectorTypicality.Examples.Thms'
```

For an axiom check, import the example header and use `#print axioms`
on `SSA.VectorTypicality.sound`, `SSA.VectorTypicality.equation_iff`
and `SSA.VectorTypicality.swap_allocations`.
