# A terminating first cut cannot justify discard

For a read-only prefix `c` and a continuation `r` that ignores
its result, the exact SC rule at a fixed part is

$$
(c\,;\,r) \simeq r
\quad\Longleftrightarrow\quad
(\exists x,\ c \le \operatorname{ret} x)\ \lor\ r \le \bot .
$$

Here both endpoints must be valid on runs. In particular, **before
a return at a fitting start, a return bound for the prefix is
necessary**. Nondivergence of the first cut does not give that bound.

[Neel Krishnaswami][credit] gives the following counterexample in
*ssa-v2*, `notes/concurrent/refinement.md` §4.15, at
`af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50`. Silmaril's
[formalization][example] and [criterion][criterion] date from
17 December 2026.

## What the first cut misses

Own the empty part of the standard heap and reserve no names.
The prefix allocates a fresh lock protecting the empty part, destroys
it and reaches bottom. The continuation returns unit.

1. The first cut ends **before** the lock allocation. Its result
   is the pending thread node, so the cut does not diverge.
2. The lock and its destruction are valid for the empty, precise
   invariant. Krishnaswami's [lock law][lock] identifies this prefix
   with bottom on runs. That is the second alternative of `RoR`.
3. A unit return is the identity continuation for a tree with unit
   results. Keeping the prefix thus preserves its divergence. A direct
   return is supported and valid too. The empty observer fits, so
   the two behaviors are distinct.

The [closed scheduler][closed] sees the difference in **every**
surrounding heap `w`.

| Program | `Machine.out` |
| --- | --- |
| Allocate, destroy, diverge, then return unit | `some {none}` |
| Return unit | `some {some (Res.mk ∅ (PUnit.unit, w))}` |

Both answers are fault-free. The first contains only divergence.
The second contains only a return with no private names. The two
`outPlus` answers differ too.

## Which statement fails?

In `lean/SSA/SC/Conc/EqPoolRunsLaw.lean` at
`3e4adae77e3afa317270ccc6437a6a327a5cf402`, the
[historical record][old] asks for discard on *trees* using
`RoR` and a nondiverging cut. At
`09a15d4ccecb905ab16935211bb858940ddeeda6` Krishnaswami
[replaced those premises][assembly] by a return bound. His
[proof of the corrected record][corrected] at `af4f7fae` is
independent of the historical one.

The counterexample refutes the original **tree premise**.
The historical region theorem was conditional on that premise.
The example supplies no total region typing and does not refute
the discard rule for totally typed read-only regions.

## Theorem index

All names below are in `SSA.RunDiscard`.

- [`discard_iff` and `discard_before_ret_iff`][criterion] use
  `LeRet` and `EquivRet` at one reservation and part. They assume W1,
  persistence, machine and formula equivariance, and no invention.
  Validity has arbitrary returns and an empty principal stop post.
  If the prefix refines bottom, Krishnaswami’s `bind_of_bot` equates
  the composite with bottom. The continuation must then refine
  bottom too, and `bot_conv` makes that condition sufficient.
  The first theorem needs no fitting start. The second uses one
  to rule out this alternative for a supported return.
- [`lockThenBot_equiv`, `cut_not_divergent` and `not_historical`][example]
  work beyond the standard heap. The record refutation needs a
  supported part admitting a fitting start and a split supplying
  the resource of a precise, supported invariant.
- [`Standard.not_historical`, `not_discard`, `outcomes` and
  `outPlus_ne`][example] specialize to every infinite name type
  with decidable equality. The [client][client] checks each
  historical premise for natural-number names. It also omits the
  **same prefix** successfully before bottom.

## Reproduce

```lean
module
import Silmaril.SSA.RunDiscard.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thms

open SSA.Designated.SC.Std

example : SSA.Ref.PoolRoLawsTrees (thr ℕ) ∧
    ¬ SSA.V3e4adae.Ref.PoolRoLawsTrees (thr ℕ) :=
  ⟨SSA.SC.Std.poolRoLawsTrees_std, SSA.RunDiscard.Standard.not_historical ℕ⟩
```

```sh
lake build --wfail +Silmaril.SSA.RunDiscard.Thms +Silmaril.SSA.KrishnaswamiPoolRunsRo.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/krishnaswami/RunDiscard.lean
lake env leanchecker --fresh Silmaril.SSA.RunDiscard.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 RunDiscard
make check CHECK_TARGETS=+Silmaril.SSA.RunDiscard.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[example]: ../../../../Silmaril/SSA/RunDiscard/Thms.lean
[criterion]: ../../../../Silmaril/SSA/RunDiscard/Criterion/Thms.lean
[lock]: ../../../../Silmaril/SSA/KrishnaswamiLawRuns/Thread/PoolLawRuns/Thms.lean
[closed]: run-cong-closed.md
[old]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Historical/Discard/Defs.lean
[assembly]: krishnaswami-pool-runs-law.md
[corrected]: krishnaswami-pool-runs-ro.md
[client]: ../../../../tests/ssa/krishnaswami/RunDiscard.lean
