# Deriving concurrent havoc laws

**Neel Krishnaswami**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../NOTICES/KrishnaswamiSSA) for provenance.
The results in [HavocDerivations](../../../../Silmaril/SSA/HavocDerivations/Thms.lean)
are new proofs using the original concurrent calculus.
[HavocResponse](#free-absorption-is-independent) proves that the
unrestricted havoc-past rule cannot be derived from its standard table.

## What L1 establishes

In `notes/concurrent/equations.md` §4.8 the two rules concern a precise
heap predicate `Q` separate from the action's declared precondition.
`model.md` I5 and `theorems.md` L1 concern validity. Neither rule is
a constructor of [CLaw](../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean)
or [Std.ax](../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean).
That omission alone cannot establish independence.

The [contexts comparison](contexts.md#laws) covers the earlier semantic
proofs under moving frames. With both endpoint validities,
`Motion.standard_commute` gives typed and open-pool equality for every
standard primitive except free. `Motion.standard_past` includes free.
`ActionRules.Laws` adds the two schemata as signature rules.
The derivations below use `CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)` instead.
Unless indicated otherwise, they work at both equation flags,
including `false`, which disallows the laws of threads and locks.

## Pinned derivations

Write `H` for havoc of `Q`, `A` for the action and `r` for the
suffix. The ghost predicate is weakened under the action result.
[Input](../../../../Silmaril/SSA/HavocDerivations/Defs.lean)
splits as `liftA (Q ∗ Pre) ∗ F`, for any concurrent remainder `F`.
Use `CDer.eqConseq` for a stronger input. Partial typing of the suffix
at the split postcondition suffices. It may use the response, diverge
or contain thread operations.

| Source rule | Original-signature result | Proof |
| --- | --- | --- |
| Commute-havoc, `H A r = A H r` | [`read_commute`](../../../../Silmaril/SSA/HavocDerivations/Read/Thms.lean) for arbitrary precise `Q` | The read's ghost argument witnesses the contents. Substitute it in the suffix, forward both reads and use congruence below havoc. |
| Havoc-past, `H A H r = A H r` | `read_past` at the same split | Forward the read, apply idempotence and restore the read. |
| Havoc-past with free | [`free_past`](../../../../Silmaril/SSA/HavocDerivations/Free/Thms.lean) when `Q` entails `ptAny x` | Convert free to exhale and exchange the two exhales. Cancel the leading havoc before removal of its own cell by `havocFree`, weakening and congruence. Reverse the exchange. |
| Free on the two-cell separating input | `repeated` proves absorption. [`FreeGuard.not_pinned`](../../../../Silmaril/SSA/ContextsComparison/FreeGuard/Thms.lean) excludes exchange. | The same terms, input and exit as `FreeGuard.repeated`, which uses the extended signature. |

## Reducing the remaining cases

[`response_iff`](../../../../Silmaril/SSA/HavocDerivations/Response/Thms.lean)
is an exact test for the split contracts above. Fix an action, arguments,
a precise `Q`, any heap assertion `R` entailing the declared precondition,
two placements and a flag. The equation for **all** frames, exits and
suffixes typed at `liftA (Q ∗ Post) ∗ F` is derivable exactly when it
is derivable for the suffix returning the response at `liftA (Q ∗ Post)`
with input `liftA (Q ∗ R)`. The forward construction `of_response` uses
the frame rule, stoup substitution and application β. The reverse
direction specializes to emp. `past_of_exchange` needs only exchange
at the suffix in question and a typing of the unmodified call.

Use `Placement.before` versus `.after` for exchange and `.both` versus
`.after` for absorption.

| Further derived cases | Scope |
| --- | --- |
| [`read_any`](../../../../Silmaril/SSA/HavocDerivations/Unknown/Thms.lean) | The cell contents are unknown. Open the value existential, apply the known read proof, then close by `CDer.eqEx`. The suffix can rely on the cell holding the returned value. |
| [`write_same`](../../../../Silmaril/SSA/HavocDerivations/Write/Thms.lean) | The cell already holds the value written. Rewrite the returned unit value in the test, apply `Std.ax.writeSame` and transport by `of_response`. |
| [`empty_placement`](../../../../Silmaril/SSA/HavocDerivations/Empty/Thms.lean) | Any primitive, even free, when `Q` entails emp. `erase_empty` generalizes the unused fresh name argument behind `DeterministicRule.exhale_choice` to arbitrary typed suffixes. |
| `available_iff_emp` | A precise unit refill available next to **every** heap is exactly emp. Apply availability next to a member of `Q`. Precision identifies the two parts of the resulting split. Disjointness forces their domain to be empty. |

## One named cell

Suppose `Q` entails `ptAny l`. It may restrict the contents, and
the reset need not restore the old value. The named location makes
the split precise. [`cell_exhale`](../../../../Silmaril/SSA/HavocDerivations/Removal/Thms.lean)
identifies the removal with free and applies `Std.ax.commute` to
move it across **any** primitive on the separate part. This gives
two original-signature results.

| Claim | Derivation |
| --- | --- |
| §4.8 `cell_past` | Move just the removal of the second reset to the left of the primitive. The first reset is now immediately followed by removal. Cancel it by `havocFree` and move removal back. The suffix can use the primitive response and the restored cell. |
| §4.11 `cell_commute_of_ignores` | If the suffix satisfies the ignores equation at the split postcondition, insert the second reset by congruence and use `cell_past`. This includes free. The suffix premise matters on the separating example above. |

## Free absorption is independent

**A precise part of at most three cells suffices.** In the original
semantics, `H free H r` and `free H r` agree. For the
[response test below](../../../../Silmaril/SSA/HavocResponse/Free/Defs.lean),
neither flag of `CDer Std.specs Std.eff Std.ax` derives their equation.
This answers the free-absorption question in the
[L1 addendum](../concurrent.md#havoc-in-the-original-concurrent-table).
The text gives havoc-past as a rule. Its validity and the rule itself
are unaffected. The question here is whether the constructors in
`lean/SSA/Conc/Rules.lean`, `Conc/EqLaw.lean` and `Std/AxAgree.lean`
at the above revision suffice without adding that rule.

Take locations `x, y, l`. Free acts on `l`, with ghost argument unit.
Let `Q` be the disjunction of these separating products.

* `x ↦ 1 ∗ y ↦ −`
* `x ↦ − ∗ y ↦ 1`
* `x ↦ 0 ∗ y ↦ 0 ∗ l ↦ 0`

Here `−` allows any value. In a common heap the values at `x, y`
determine the entire part, even where the first two alternatives overlap.
Aliasing eliminates alternatives that require two copies of one key.
The input is exactly `liftA (Q ∗ Pre)`. The suffix sends free's
response straight to the exit requiring `liftA (Q.wk ∗ Post)`.

### Why the original rules cannot prove it

The new [interpretation](../../../../Silmaril/SSA/HavocResponse/Defs.lean)
changes only the predicate of unit inhales. It can restrict a refill to
all-zero parts when the predicate has such a member, requires two
distinct keys and contains the full first two alternatives above.
For distinct keys in this example, the only selected part is the triple.
Start with `x ↦ 1 ∗ y ↦ 1` beside `l ↦ 0`. The first reset of
`H free H r` cannot refill while `l` is occupied. In `free H r`
the cell is gone by then, so the refill can run and the program can
exit. The [pool comparison](../../../../Silmaril/Proofs/SSA/HavocResponse/Comparison.lean)
uses Krishnaswami's converse bridge for token-free trees
(`lean/SSA/Thread/PoolUnbridgeOrder.lean`, revision
`dc2923236a7349a66e9b3a9670d6590f23c112b5`) to recover a matching
exit from any alleged interpreted pool equality.

The crucial step is [soundness for every original judgment](../../../../Silmaril/SSA/HavocResponse/Sound/Thms.lean).
Selection fixes single-cell and available inhales. Two mandatory keys
also prevent selection at a fresh argument where availability is required.
A precise enlargement retains both keys and the same unique zeroed
member. Otherwise a missing key would allow extension by a compatible
two-cell member, violating precision. This gives the
[moving-frame comparison](../../../../Silmaril/SSA/HavocResponse/Peak/Thms.lean)
for successive resets. In the proof, a target table accepts only
semantically verified prefix agreements. Every original table entry is
preserved, and the induction includes effect transfer, recursive labels
and the outer thread laws.

In [`SSA.HavocResponse.Free`](../../../../Silmaril/SSA/HavocResponse/Thms.lean),
`precise`, `bound`, `entry_inhabited` and `typed` check the example.
`standard` proves the original typed-tree and pool comparisons.
`separated` distinguishes the interpreted pools. `not_derivable`
excludes the original response equation for every infinite name type
and both flags. By `response_iff`, `not_universal` excludes the law
quantified over all frames, exits and typed suffixes. `obstruction`
applies the same argument to other predicates whose selected refills
all require the freed key.

The [client](../../../../tests/ssa/HavocResponse.lean) expands the
response equation and derives it with `ActionRules.Laws.absorb`.
Thus the extension strictly enlarges derivability. The
[base S2 separation](https://github.com/hiloopai/silmaril-lean/pull/13123)
uses an empty equation table. This concurrent result uses the full
standard table and makes no claim about weakening or label equations.

Additional checks from the repository root follow.

```sh
lake build --wfail +Silmaril.SSA.HavocResponse.Thms +Silmaril.SSA.ContextsComparison.ActionRules.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/HavocResponse.lean
lake env leanchecker --fresh Silmaril.SSA.HavocResponse.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 HavocResponse
```

## Allocation and changes of footprint

[`alloc_commute` and `alloc_past`](../../../../Silmaril/SSA/HavocDerivations/Allocation/Thms.lean)
work when `Q` entails `ptAny l`. The suffix can use the returned
name and both cells. The proof moves the two halves of the reset
separately.

1. `inhale_alloc` expands allocation into a fresh name and an
   inhale, then exchanges the two inhales. This works for an
   **arbitrary** heap predicate, even when it can block.
2. `exhale_alloc` identifies removal of the restricted cell with
   free, then commutes free with allocation. The original
   `Std.ax.commute` supplies the latter step.
3. Idempotence yields absorption. No step erases the fresh address
   from the result or requires the release window to be invisible.

There is a stronger result. Suppose the input is `liftA P ∗ F`,
`P` entails a precise `Q`, and each heap in `P` has domain of
size at most one. **`alloc_small` derives both laws for havoc of
`Q`**, even when a refill can have many cells. There is no bound
on `F` and no requirement to give a location term.

* [`small_exhale`](../../../../Silmaril/SSA/HavocDerivations/Entry/Thms.lean)
  moves the removal past any separate primitive. Split off the
  empty case, open an existential for the address in the one-cell
  case, then use exhale weakening on each side. Neither program
  mentions the auxiliary witness.
* For allocation, combine this with `inhale_alloc`. To derive
  absorption, exchange at the suffix **including the second
  reset**, then collapse the adjacent resets after allocation.
  This applies the size bound only to the incoming part.
* The client uses [the one-cell and two-cell alternatives](../../../../Silmaril/SSA/SpawnLaws/Havoc/Defs.lean)
  from the free example. It starts in the one-cell alternative,
  allows either on refill and returns the allocated address.

### Using the laws of threads

At flag `true`, **`alloc_bounded` derives both laws for any uniform
finite bound on the incoming part**. The client takes the bound
two and admits both alternatives of the example at entry.

| Step | Evidence |
| --- | --- |
| Describe the removed heap by a logical witness | [`bounded_cover`](../../../../Silmaril/SSA/HavocDerivations/Cover/Thms.lean) uses a nested sum and product of units and locations to list up to `n` keys. For each list the separating product of its cell predicates is a standard thread formula. Existential closure describes exactly the heaps of size at most `n`. No equivariant choice of an order on names is required. |
| Exchange the two local prefixes | [`formula_exhale`](../../../../Silmaril/SSA/HavocDerivations/Local/Thms.lean) uses [§4.12 commute-local](../../../../Silmaril/SSA/ThreadLaws/Commute/Thms.lean). Removal is the child, the primitive returns its result in the parent and the join returns emp. Both prefixes are local and totally typed. Stoup and application β give the equation on the original syntax. |
| Close the witness | `bounded_exhale` narrows both removals to the intersection of the entry predicate and the witnessed formula. Exhale weakening and existential elimination give exchange for the original precise removal with any independent primitive. |

The inhale is outside the two local prefixes. For allocation,
`inhale_alloc` moves it separately. This argument does not
classify an inhale as local or assume that it always succeeds.

### Unbounded precise parts

[Unbounded removal](unbounded-removal.md) derives outer exhale
exchange on a split input for read, changing write, free and binary
choice. It keeps the removed part in the parent. For full havoc,
the guide isolates the remaining obligations involving refill.

[`cover_iff`](../../../../Silmaril/SSA/HavocDerivations/Boundary/Thms.lean)
characterizes the use of **one existential over a standard value
type** to cover the input by heap predicates represented by thread
formulas. Such a cover exists exactly when the input parts have a
uniform size bound. Every key owned by a formula belongs to the
support of the environment producing it (`keys_in_support`).
Every standard value context, including the witness, has a uniform
bound on the size of that support (`context_bound`).

[A chain of pointers](../../../../Silmaril/SSA/HavocDerivations/Boundary/Defs.lean)
ending in the number zero determines the split by following its
root in the whole heap (`chains_determinate`). Even at a fixed
root it can have every positive length (`chains_size`). Thus
`chains_no_cover` rules out this particular formula argument.

An **increasing family of original derivations** still suffices
for a semantic conclusion. `alloc_cover` restricts only the input
to `upToSize Q n`. Every split input occurs for some `n`
(`covers_input`). Apply [standard soundness](../../../../Silmaril/SSA/OuterSoundness/Sound.lean)
at that bound. `pools_of_cover` gives both validities and open
pool equality on the unrestricted input. The client performs this
construction for the chain. It uses no extended signature and
does not infer a single derivation by an infinitary rule.

## Limits

[Changing writes](write-excursion.md) derives exchange under allocation
of the destination. For a pre-owned destination and a reset of one
unrestricted cell, it reduces the full split schema to one restoring
equation. That equation and exchange across choice remain open. For general precise
predicates these proofs do not settle either placement across
changing writes or choice. The free separation uses release of
an address, so it does not settle those questions. For [allocation](havoc-allocation.md)
the [inner cutoff](havoc-depth.md) is one cell. Larger private
responses on token-free inputs [require fork cancellation and motion](havoc-outer.md).
The full outer question concerns inputs with no uniform size bound. Finiteness of
each individual heap does not supply a bound for an entire predicate.
The semantic results above need no such bound.

## Check the API

```lean
module
import Silmaril.SSA.HavocDerivations.Thms

#check SSA.HavocDerivations.read_commute
#check SSA.HavocDerivations.read_past
#check SSA.HavocDerivations.free_past
#check SSA.HavocDerivations.repeated
#check SSA.HavocDerivations.response_iff
#check SSA.HavocDerivations.read_any
#check SSA.HavocDerivations.write_same
#check SSA.HavocDerivations.empty_placement
#check SSA.HavocDerivations.alloc_commute
#check SSA.HavocDerivations.alloc_past
#check SSA.HavocDerivations.alloc_small
#check SSA.HavocDerivations.small_exhale
#check SSA.HavocDerivations.bounded_cover
#check SSA.HavocDerivations.formula_exhale
#check SSA.HavocDerivations.bounded_exhale
#check SSA.HavocDerivations.alloc_bounded
#check SSA.HavocDerivations.cover_iff
#check SSA.HavocDerivations.chains_no_cover
#check SSA.HavocDerivations.alloc_cover
#check SSA.HavocDerivations.pools_of_cover
#check SSA.HavocDerivations.cell_exhale
#check SSA.HavocDerivations.cell_past
#check SSA.HavocDerivations.cell_commute_of_ignores
```

The [client](../../../../Silmaril/SSA/HavocDerivations/Tests.lean)
returns the actual read, allocation and choice results, instantiates
absorption with a changing write and compares both laws on the
two-cell input. Run from the repository root.

```sh
lake build --wfail +Silmaril.SSA.HavocDerivations.Tests
lake env leanchecker --fresh Silmaril.SSA.HavocDerivations.Thms
```
