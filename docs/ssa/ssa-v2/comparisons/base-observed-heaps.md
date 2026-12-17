# Base S2 · Reconstructing a fresh return from heap executions

**Neel Krishnaswami**, *ssa-v2*, [notice][notice],
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10–11, 6.1 (S2),
`notes/lab-assertions-theory.md` §§1.3, 1.9 and
`lean/SSA/{Ref/Sound,Ref/Replace,Std/Specs}.lean`.
The construction and proofs here are independent. They use the original
123 base rules, five standard heap contracts, standard sequential effects,
empty region axiom table and an infinite name type with decidable equality.

**An alias need only be safe. It can violate the return promise.**
For finite single-exit heap code, separate the checks for typing and
for equality. This constructs both premises of the [implementation
test](base-witness-programs.md) directly in the caller context.
No external witness, alternate proof, pure selector or visibility
assumption is needed.

With [separately typed allocation expansion](base-observation-congruence.md),
one partial typing at the original fresh exit suffices for every caller
substitution. That result removes the alias test for these finite producers.

## Which heaps must pass?

In [`SSA.HeapTypicality.Observed`][api], [`Path A d n`][defs] allows
direct jumps, pure bindings and cases, explicit generation, all five
real actions and globally functional observations. Depth is bounded by
`d`. At most `n` allocations and explicit generators occur per path.

| Check | What it supplies |
| --- | --- |
| [`LocalPost n`][local] on the **original** code | No fault on the owned heap. Check the post on unframed exits with at most `n` binders avoiding the parameters. `total` types the fully [staged][stage] program totally and nonblocking for any post and uniformly bounded input heap size. |
| Exact input and local post `freshExit Q` | `strong` types the staged program after **any** simultaneous substitution, fresh for the whole caller. No output uniqueness or check on aliases. |
| Each owned input belongs to [`safe`][defs] | `checkSafe` builds an ordinary partial typing at unrestricted return. `compare` proves the inline and staged programs equal there at every substitution. No promised output on aliases. |
| Both checks, exact input and `NoChoice Q` | `equation` compares the **original** code with its specification. Alternatively, `fresh` takes the [single-address trial](base-isolated-cell.md) in place of the local post. Its proof may use every rule. |
| At each replacement, check `Path` and `safe` on the producer input | `Checked.substitute` and `.weaken` transport all four judgments. `meet` unions entry domains. `ex` hides a witness even across witness-dependent cuts. The surrounding terms may contain loops. |

The [backward calculation][ordinary] chooses an instruction footprint
and residual frame, then checks the continuation on every separated
post, including allocation at a dangling parameter. At an observation
choose an answer and a part offering it. Keep the frame and check
**all** compatible parts for that same answer. The calculation
ignores the final value and heap. It uses equivariant sets and need
not be decidable.

For the [strong typing][runs], name the input heap and each read's
specification argument by region existential rules. Each separated
post, restricted to fresh replies for allocation, [reconstructs][steps]
a genuine step. A functional observation is enabled by fault freedom.
It returns its witness to a label with the actual heap intact by
[read-only invariance][relay]. The [freshness proof][comparison] bounds
the output names by the original parameters and the run's binders.
Replacement now applies to the staged program.

## Two allocation aliases

The [live example][example] generates `a`, allocates key `k` holding
that pointer, observes `k`, reads the cell, frees it and returns the
word. The observation offers any pointer at `k`. **Only if `k = a`**
does it also offer zero. The actual heap holds the pointer.

- `safe_empty` holds even on the alias. `number` and `needs_fresh`
  show that every trial proof needs `opFresh` to exclude zero.
- Even with that rule, `pointer` forces **every** pointer into the
  inline exit. `no_direct` rules out even partial retyping at the
  stronger exit. The [inversion proof][force] uses a real return to
  the empty heap to exclude a hidden frame and read-only invariance.
- `remaining`, `escaping` and `stopped` locate the example in the
  uniformly visible residual and exclude the earlier relay stopping
  at allocation. `comparison` proves the original equation.

For [a guard disabled on the alias](base-observation-relays.md#where-reconstruction-stops),
the [client][client] proves failure of `safe` and checks a separate
proof of the whole equation. Thus the test is sufficient only.
For the [isolated counterexample](base-visible-model.md), staging still
constructs a total implementation, but the comparison is underivable.
Visibility excludes the specific change of ownership used in that proof.
Unrestricted visible S2 and both [general entry equations][records]
remain open. The synthesis does not traverse feedback, existing
label calls, parallel code, inhales or exhales.

## Reproduce

```sh
m=Silmaril.SSA.BasePreservation.ObservedHeaps.Thms
r=Silmaril.SSA.BasePreservation.ObservationRelay.Example.Thms
lake build --wfail +$m +$r
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ObservedHeaps.lean
lake env leanchecker --fresh $m
make check CHECK_TARGETS="+$m +$r"
node tests/ssa/krishnaswami/check_docs.cjs
```

Use the same client imports for the [transitive axiom audit][audit].

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/HeapTypicality/Observed/Thms.lean
[defs]: ../../../../Silmaril/SSA/HeapTypicality/Observed/Defs.lean
[local]: ../../../../Silmaril/SSA/HeapTypicality/Blocks/Defs.lean
[stage]: ../../../../Silmaril/SSA/BasePreservation/StagedObservation/Defs.lean
[relay]: observed-block.md
[ordinary]: ../../../../Silmaril/Proofs/SSA/HeapTypicality/Observed/Ordinary.lean
[runs]: ../../../../Silmaril/Proofs/SSA/HeapTypicality/Observed/Local.lean
[steps]: ../../../../Silmaril/Proofs/SSA/HeapTypicality/Observed/Steps.lean
[comparison]: ../../../../Silmaril/Proofs/SSA/HeapTypicality/Observed/Compare.lean
[example]: ../../../../Silmaril/SSA/BasePreservation/ObservedHeaps/Thms.lean
[force]: ../../../../Silmaril/Proofs/SSA/BasePreservation/ObservedHeaps/Force.lean
[client]: ../../../../tests/ssa/ObservedHeaps.lean
[records]: ../release.md#base-19-record-equations
[audit]: ../checks.md#checking-a-silmaril-checkout
