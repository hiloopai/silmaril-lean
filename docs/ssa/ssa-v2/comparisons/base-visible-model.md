# Base S2 · Which outputs can the allocation counterexample distinguish?

**Neel Krishnaswami**, *ssa-v2*, [notice][notice],
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.10–11, 6.1 (S2),
`notes/lab-assertions-theory.md` §§1.3, 1.9 and
`lean/SSA/{Ref/Replace,Ref/Sound,Std/Specs}.lean`.
These independent proofs use all 123 base rules, the five standard heap
contracts, standard effects, infinite decidable names and no region axioms.

The [allocation model](inline-independence.md) refutes S2 for an
**isolated** output by writing 1 to a reserved cell initially holding 0.
**A uniformly visible trial rules out this change on return, even for
recursive producers.** The same model satisfies both proposed entry
equations. Their syntactic derivability is a separate question.

## Competing claims on one cell

Fix an environment and a one-name output contract `Q` with `NoChoice Q`.
Can the same reply and whole heap admit two splits, one leaving key
`z` to the frame and the other claiming it? Exactly two facts are
needed together.

1. `z` does not occur in the original parameter tuple.
2. The contract admits a fresh cell whose address disappears when
   that cell is removed. Its own word may point to itself.

An address returned to the caller or stored at an old key fixes the
owned part [uniquely](base-visible-addresses.md). For the converse,
[add just `z`][ownership]. The [failed detection test](base-isolated-cell.md)
supplies two splits. The rejected witness must be `z`, hence owns that
key. The accepted witness and the old parameters exclude it from the
other owned part. Both splits of the whole therefore exist.

| [Public API in `SSA.BasePreservation.VisibleModel`][api] | What it settles |
| --- | --- |
| `cross_iff`, `clear_iff` | Exact ownership criterion. A substitution need only be checked on enabled environments and at the **selected** key. |
| [`fixed`, `preserves`][preserve] | For any total typing at the substituted old exit, preserve the number and grade in the interpretation whenever this crossing is excluded. Frame the empty footprint with input inhabitation to remove disabled environments. In particular any uniformly visible trial suffices. |
| `no_writer` | The writing premise of [`InlineModel.separate`][inline] fails on **every** input subdomain admitting the two reserved cells, at any stoup and grade. |
| [`meet`, `ex`][records] | Both record equations hold in `InlineModel.Interpreted`. Framing distributes over union and hiding. At a hidden witness weaken only the three key expressions and use semantic label equality. |

This excludes one method of refuting visible S2. It does not identify
all outcomes of the two translated producers or prove their equation.
For the [two record rules](../release.md#base-19-record-equations),
it rules out **any** separation by this interpretation. No converse to
soundness is used.

## Compare the two implementation obligations

The [public client][client] uses three distinct address parameters and
an inhabited reserved heap for a [coarse pointer return](base-coarse-observe.md).
It also runs the [finite heap synthesis](base-observed-heaps.md)
on the isolated counterexample. There the staged program has a **total
nonblocking typing at the stronger exit**. Yet no stoup admits an
equation with the original on the shifted input, and the backward
safety test fails. Thus constructing the implementation alone cannot
justify the comparison in general.

```sh
m=Silmaril.SSA.BasePreservation.VisibleModel.Thms
r=Silmaril.SSA.BasePreservation.ObservedHeaps.Thms
lake build --wfail +$m +$r
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/VisibleModel.lean
lake env leanchecker --fresh $m
make check CHECK_TARGETS="+$m +$r"
node tests/ssa/krishnaswami/check_docs.cjs
```

Use these roots for the [transitive axiom audit](../checks.md#checking-a-silmaril-checkout).

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/BasePreservation/VisibleModel/Thms.lean
[ownership]: ../../../../Silmaril/Proofs/SSA/BasePreservation/VisibleModel/Ownership.lean
[preserve]: ../../../../Silmaril/Proofs/SSA/BasePreservation/VisibleModel/Preservation.lean
[inline]: ../../../../Silmaril/SSA/BasePreservation/InlineModel/Thms.lean
[records]: ../../../../Silmaril/Proofs/SSA/BasePreservation/VisibleModel/Records.lean
[client]: ../../../../tests/ssa/VisibleModel.lean
