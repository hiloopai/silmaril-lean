# When a released cell becomes visible

**Neel Krishnaswami** describes these failed equations in *ssa-v2*,
`notes/concurrent/equations.md` §4.13, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md) for the source
tree, permission and attribution. The witnesses, derivations and proofs in
[HeapInterference](../../../Silmaril/SSA/HeapInterference/Thms.lean) are new
Silmaril work. The pinned calculus is unchanged.

## What the competitor sees

Let the writer own address 42, initially holding 7, and ask it to write 9.
A second region starts with an empty heap and tries to inhale 42 ↦ 0.
Both regions know the address. Neither needs a lock or thread token.

| Point in the run | Writer's part | Competitor's part |
| --- | --- | --- |
| Before exhale | 42 ↦ 7 | empty |
| After exhale | empty | empty |
| After the competitor inhales | empty | 42 ↦ 0 |

The competitor has returned. The writer's inhale has an empty set of
outcomes because the two cells cannot be joined. In the atomic-write run,
42 stays in the writer's domain, even after return. The competitor cannot
reach that last state. In particular, the distinction is observable before
either program needs to produce a final result.

The [public client](../../../tests/ssa/heap-interference/Client.lean) proves
this example over integer addresses. The library works over any infinite
type of names with decidable equality. Old contents for the wildcard input
may be any standard heap value. The examples use natural-number literals
for the specified contents.

## Typed API

Import `Silmaril.SSA.HeapInterference.Thms`. Names below are in
`SSA.HeapInterference`. A `Counterexample p n r s` gives two actual
partial `CDer` typings at the same input and exit, and refutes `PoolEqAt`.
The input `cell 𝔸 p` owns exactly one cell. Use `none` for arbitrary
contents or `some m` for the numeral `m`. The exit `target 𝔸 n` returns
unit with the cell holding `n`. The two effects may differ.

| §4.13 equation | Public theorem | Witness or premise |
| --- | --- | --- |
| exhale-inhale | `exhale_inhale n` | `CTm.havoc` of a strictly exact cell followed by return. `exact_cell` proves strict exactness. |
| write-refill | `write_refill n` | Atomic write versus exhale of a wildcard cell and inhale of the new value. `fixed_write_refill` proves agreement in every fixed frame. |
| havoc-write | `havoc_write n` | A wildcard havoc followed by the same atomic write. |
| replace | `replace m n` | Total real write from an exact input versus exhale, one fresh name, inhale and return of the bound unit witness. |
| discard with fixed-frame read-only behavior | `discard n` | Sequence exact havoc with an exit that ignores its result. `fixed_readOnly` proves `Machine.Ro`. `not_moving_readOnly` refutes `Machine.psiRo`. |

Use `.left` and `.right` for typings, `.separated` for semantic failure
and `.not_derivable b L` to rule out a derivation at either flag and any
unit-exit refinement. Use `.symm` for the other orientation.
`.ignoreUnit` sequences the left region with a continuation that returns
unit. For example, `(replace (𝔸 := ℤ) 7 9).ignoreUnit` includes the
stoup let on the implementation side.

For replacement, `write_exact .tot` has the nonblocking write effect.
`noChoice` proves the pinned `Ref.NoChoice` predicate, including uniqueness
of the witness. `fresh_post` proves the existential postcondition with
freshness equals the ordinary postcondition. The generated name is unused.
The client also verifies surjectivity of the model's name injection.
`specification_typed` is partial. The distinguishing move is possible
immediately after exhale, before name generation.

## How the observation reaches the calculus

* [Runs](../../../Silmaril/SSA/HeapInterference/Runs.lean) uses
  `Machine.threadEnv` from `lean/SSA/Par/Along.lean` and the steps from
  `lean/SSA/Std/HeapAlongSteps.lean`. `interference` constructs an
  `ARuns` witness with no fresh names. `holding_final`, `inhale_empty`,
  `inhale_blocked` and `inhale_no_step` characterize the obstruction.
  `return_excludes` and `store_excludes` exclude finite coverage.
* [Typing](../../../Silmaril/SSA/HeapInterference/Typing.lean) and
  [Trees](../../../Silmaril/SSA/HeapInterference/Trees.lean) connect
  `lean/SSA/Conc/Rules.lean` and `Conc/EqLaw.lean` to embedded base trees.
  `competitor_typed` and `den_competitor` identify the opponent with a
  partially typed λ_lab region. The one-name statement follows the shape
  of `lean/SSA/Ref/Replace.lean`.
* [Pool](../../../Silmaril/SSA/HeapInterference/Pool.lean) checks the
  named environment, initial fit and support. `not_refNom` uses the
  finite coverage clause from `lean/SSA/Par/AlongNom.lean`.
  `not_showsLe` uses Krishnaswami's later
  [converse bridge](../../../Silmaril/SSA/KrishnaswamiExtensions/Thread/PoolUnbridgeOrder/Thms.lean)
  at revision `dc2923236a7349a66e9b3a9670d6590f23c112b5` with no stop
  token. `input_mem` supplies an inhabited token-free part with known
  name set consisting of the address alone. `release_not_poolEq` uses
  this part to challenge the universal equation.
* [OuterSoundness.region](../../../Silmaril/SSA/OuterSoundness/Sound.lean)
  turns a hypothetical derivation into the refuted pool equality.

## Limits

The failed comparison runs from the releasing tree to the retaining
tree. Refuting equality needs only this direction. The observation is
finite reachability in the standard ghost-aware machine. It entails no
claim of unequal closed-program return sets, fairness, or behavior after
ghost erasure. The partial discard example does not have the premises of
the concurrent discard rule, which requires total typing and the concurrent
read-only effect. No unrestricted total typing of refill is claimed.
Other §4.13 failures, including nontermination and local exchange, are
outside this topic.

## Reproduce

```sh
make check CHECK_TARGETS=+Silmaril.SSA.HeapInterference.Thms
lake env lean -DwarningAsError=true tests/ssa/heap-interference/Client.lean
lake env lean -DwarningAsError=true tests/ssa/heap-interference/Audit.lean
lake env leanchecker --fresh Silmaril.SSA.HeapInterference.Thms
```

The audit checks that the public import reaches every module in the topic,
then follows dependencies of SSA declarations through private proof bodies.
