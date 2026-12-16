# Deriving concurrent havoc laws

**Neel Krishnaswami**, *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA) for provenance.
The results in [HavocDerivations](../../../../../Silmaril/SSA/HavocDerivations/Thms.lean)
are new proofs using the original concurrent calculus.

## What L1 establishes

In `notes/concurrent/equations.md` §4.8 the two rules concern a precise
heap predicate `Q` separate from the action's declared precondition.
`model.md` I5 and `theorems.md` L1 concern validity. Neither rule is
a constructor of [CLaw](../../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean)
or [Std.ax](../../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean).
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
[Input](../../../../../Silmaril/SSA/HavocDerivations/Defs.lean)
splits as `liftA (Q ∗ Pre) ∗ F`, for any concurrent remainder `F`.
Use `CDer.eqConseq` for a stronger input. Partial typing of the suffix
at the split postcondition suffices. It may use the response, diverge
or contain thread operations.

| Source rule | Original-signature result | Proof |
| --- | --- | --- |
| Commute-havoc, `H A r = A H r` | [`read_commute`](../../../../../Silmaril/SSA/HavocDerivations/Read/Thms.lean) for arbitrary precise `Q` | The read's ghost argument witnesses the contents. Substitute it in the suffix, forward both reads and use congruence below havoc. |
| Havoc-past, `H A H r = A H r` | `read_past` at the same split | Forward the read, apply idempotence and restore the read. |
| Havoc-past with free | [`free_past`](../../../../../Silmaril/SSA/HavocDerivations/Free/Thms.lean) when `Q` entails `ptAny x` | Convert free to exhale and exchange the two exhales. Cancel the leading havoc before removal of its own cell by `havocFree`, weakening and congruence. Reverse the exchange. |
| Free on the two-cell separating input | `repeated` proves absorption. [`FreeGuard.not_pinned`](../../../../../Silmaril/SSA/ContextsComparison/FreeGuard/Thms.lean) excludes exchange. | The same terms, input and exit as `FreeGuard.repeated`, which uses the extended signature. |

## Reducing the remaining cases

[`response_iff`](../../../../../Silmaril/SSA/HavocDerivations/Response/Thms.lean)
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
| [`read_any`](../../../../../Silmaril/SSA/HavocDerivations/Unknown/Thms.lean) | The cell contents are unknown. Open the value existential, apply the known read proof, then close by `CDer.eqEx`. The suffix can rely on the cell holding the returned value. |
| [`write_same`](../../../../../Silmaril/SSA/HavocDerivations/Write/Thms.lean) | The cell already holds the value written. Rewrite the returned unit value in the test, apply `Std.ax.writeSame` and transport by `of_response`. |
| [`empty_placement`](../../../../../Silmaril/SSA/HavocDerivations/Empty/Thms.lean) | Any primitive, even free, when `Q` entails emp. `erase_empty` generalizes the unused fresh name argument behind `DeterministicRule.exhale_choice` to arbitrary typed suffixes. |
| `available_iff_emp` | A precise unit refill available next to **every** heap is exactly emp. Apply availability next to a member of `Q`. Precision identifies the two parts of the resulting split. Disjointness forces their domain to be empty. |

## One named cell

Suppose `Q` entails `ptAny l`. It may restrict the contents, and
the reset need not restore the old value. The named location makes
the split precise. [`cell_exhale`](../../../../../Silmaril/SSA/HavocDerivations/Removal/Thms.lean)
identifies the removal with free and applies `Std.ax.commute` to
move it across **any** primitive on the separate part. This gives
two original-signature results.

| Claim | Derivation |
| --- | --- |
| §4.8 `cell_past` | Move just the removal of the second reset to the left of the primitive. The first reset is now immediately followed by removal. Cancel it by `havocFree` and move removal back. The suffix can use the primitive response and the restored cell. |
| §4.11 `cell_commute_of_ignores` | If the suffix satisfies the ignores equation at the split postcondition, insert the second reset by congruence and use `cell_past`. This includes free. The suffix premise matters on the separating example above. |

## Allocation and changes of footprint

[`alloc_commute` and `alloc_past`](../../../../../Silmaril/SSA/HavocDerivations/Allocation/Thms.lean)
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

* [`small_exhale`](../../../../../Silmaril/SSA/HavocDerivations/Entry/Thms.lean)
  moves the removal past any separate primitive. Split off the
  empty case, open an existential for the address in the one-cell
  case, then use exhale weakening on each side. Neither program
  mentions the auxiliary witness.
* For allocation, combine this with `inhale_alloc`. To derive
  absorption, exchange at the suffix **including the second
  reset**, then collapse the adjacent resets after allocation.
  This applies the size bound only to the incoming part.
* The client uses [the one-cell and two-cell alternatives](../../../../../Silmaril/SSA/SpawnLaws/Havoc/Defs.lean)
  from the free example. It starts in the one-cell alternative,
  allows either on refill and returns the allocated address.

### Using the laws of threads

At flag `true`, **`alloc_bounded` derives both laws for any uniform
finite bound on the incoming part**. The client takes the bound
two and admits both alternatives of the example at entry.

| Step | Evidence |
| --- | --- |
| Describe the removed heap by a logical witness | [`bounded_cover`](../../../../../Silmaril/SSA/HavocDerivations/Cover/Thms.lean) uses a nested sum and product of units and locations to list up to `n` keys. For each list the separating product of its cell predicates is a standard thread formula. Existential closure describes exactly the heaps of size at most `n`. No equivariant choice of an order on names is required. |
| Exchange the two local prefixes | [`formula_exhale`](../../../../../Silmaril/SSA/HavocDerivations/Local/Thms.lean) uses [§4.12 commute-local](../../../../../Silmaril/SSA/ThreadLaws/Commute/Thms.lean). Removal is the child, the primitive returns its result in the parent and the join returns emp. Both prefixes are local and totally typed. Stoup and application β give the equation on the original syntax. |
| Close the witness | `bounded_exhale` narrows both removals to the intersection of the entry predicate and the witnessed formula. Exhale weakening and existential elimination give exchange for the original precise removal with any independent primitive. |

The inhale is outside the two local prefixes. For allocation,
`inhale_alloc` moves it separately. This argument does not
classify an inhale as local or assume that it always succeeds.

### Unbounded precise parts

[`cover_iff`](../../../../../Silmaril/SSA/HavocDerivations/Boundary/Thms.lean)
characterizes the use of **one existential over a standard value
type** to cover the input by heap predicates represented by thread
formulas. Such a cover exists exactly when the input parts have a
uniform size bound. Every key owned by a formula belongs to the
support of the environment producing it (`keys_in_support`).
Every standard value context, including the witness, has a uniform
bound on the size of that support (`context_bound`).

[A chain of pointers](../../../../../Silmaril/SSA/HavocDerivations/Boundary/Defs.lean)
ending in the number zero determines the split by following its
root in the whole heap (`chains_determinate`). Even at a fixed
root it can have every positive length (`chains_size`). Thus
`chains_no_cover` rules out this particular formula argument.

An **increasing family of original derivations** still suffices
for a semantic conclusion. `alloc_cover` restricts only the input
to `upToSize Q n`. Every split input occurs for some `n`
(`covers_input`). Apply [standard soundness](../../../../../Silmaril/SSA/OuterSoundness/Sound.lean)
at that bound. `pools_of_cover` gives both validities and open
pool equality on the unrestricted input. The client performs this
construction for the chain. It uses no extended signature and
does not infer a single derivation by an infinitary rule.

## Limits

For a named cell, exchange across changing writes and choice with
an arbitrary suffix remains open here. For general precise
predicates these proofs do not settle either placement across
changing writes or choice, or absorption across free. For allocation
the remaining cases concern larger incoming parts at flag `false`
and inputs with no uniform size bound at flag `true`. Finiteness of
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

The [client](../../../../../Silmaril/SSA/HavocDerivations/Tests.lean)
returns the actual read, allocation and choice results, instantiates
absorption with a changing write and compares both laws on the
two-cell input. Run from the repository root.

```sh
lake build --wfail +Silmaril.SSA.HavocDerivations.Tests
lake env leanchecker --fresh Silmaril.SSA.HavocDerivations.Thms
```
