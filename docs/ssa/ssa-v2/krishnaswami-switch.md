# Decision 72 · Which meaning does a judgement have?

**Use `SSA.V945d6214.Ref.CJudg.Sem` for the reading on runs.**
[Neel Krishnaswami][notice] made it the default in *ssa-v2*,
`notes/lab-assertions-fork.md` §9, decision 72. His table in
`notes/concurrent/invariant-safety.md` §7.12 now applies to Lean.
This release implements the **change of names**. It adds no inference
rules and weakens no theorem hypotheses.

Import [`Silmaril.SSA.KrishnaswamiSwitch.Thms`][api]. The new
names below are relative to `SSA.V945d6214`. Qualify them when
working across versions. For example, `SSA.Designated.Ref.CJudg.Sem`
still takes a segment effect interpretation. The [complete name
map](switch-names.tsv) gives the two upstream spellings and the two
public names for each declaration.

## Choose the predicate

The [13 predicates][defs] use the existing judgement type. For an
equation, the flag selects an equality. At the standard heap both
flags of the new equality compare all five pool observations.

| In `Ref.CJudg` | Safety of a partial SC typing | Effect clause | Equality parameter |
| --- | --- | --- | --- |
| `Sem E` | Validity on runs | Exit tags and predicates on the run order | `Bool → EqSemRuns T` |
| `SemRunsSeg E Es` | Validity on runs | Segments, interpreted by `Es` | `Bool → EqSemRuns T` |
| `SemSeg E Es` | Thread by thread | Segments, interpreted by `Es` | `Bool → EqSem T` |

**Total safety stays threadwise in all three.** Use `SemIn`,
`SemInRunsSeg` or `SemInSeg` to supply a moded safety relation.
`SafeByThread.safe` gives the one-way implication to the new safety
clause. [Examples of valid runs without threadwise safety](krishnaswami-runs.md)
explain why the converse would change the theory.

## Choose the theorem

| Import under `Silmaril.SSA.KrishnaswamiSwitch` | Public names and limits |
| --- | --- |
| [`Conc.Thms`][conc] | `Ref.CDerOn.soundIn` takes the safety relation, model and rule hypotheses. `sound` uses the SC relation. `reg_valid`, `regT_valid`, `lab_valid` and `ctxEq` specialize the conclusion. |
| [`Std.Thms`][std] | `SC.Std.CDerOn.sound_std` and `SC.Std.CEq.sound_std` discharge the laws and determinacy. They retain checks for enabled unrestricted uniformity and total read-only invariance. `SC.Std.prog3_ctxEq` uses a smaller rule set and has neither premise. |
| [`RA.Thms`][ra] | `RAV.sound_ra_std` uses partial SC run validity through erasure. `RAV.sound_ra_std_byThread` keeps native threadwise safety with effects on the run order. `RAV.run_triple_std` gives the [native closed scheduler triple](krishnaswami-ra-end-runs.md). The `_seg` and `_runsSeg` results keep segment effects. |

Krishnaswami keeps `EqSem` and `EqSemRuns`, `poolEq` and
`poolEqRuns`, and `Sat` and `SatOrder` distinct. The new predicates
use [inductive determinacy](krishnaswami-det-runs.md).
No earlier namespace changes meaning. The [client][client] uses the
generic rule guards, the guard-free SC example, both RA triples and
all three judgement predicates in a single import.

At this pin, `eqEffectReg` and `eqEffectLab` still require the inner
flag. The standard generator `acquire1` still has no effect tag.
The [whole-lock effect theorem](krishnaswami-acquire-full.md) and
[Silmaril’s checked extension](comparisons/run-effect-rules.md)
address the proposed changes separately. For the frozen rules,
[Silmaril’s derivation theorem](comparisons/standard-semorder.md)
does not need the two semantic guards above. Extending total
transfer while keeping unrestricted total invariance is
[unsound](comparisons/standard-semorder.md#why-the-two-unrestricted-rules-cannot-coexist).
The [living ledger](current.md#which-source-files-changed) tracks
subsequent revisions.

## What changed in the source?

| Revision | Lean tree | Notes tree |
| --- | --- | --- |
| `8f8ab9a13a7dcc8efa26612c9f074a36c7fd6642` | `a78f4c0ee3d5accdd93d6d7d599a0c3f19bacc8a` | `918c185dd62b9286cbbcccceb5a31831248d022c` |
| `945d621412185caf8742b5dff0f7ac512a6180b3` | `c59a364a5df12d0a459d32b953497abd1130f7a8` | `8424f2864690156393ebe4ef661737b2692a2973` |

The [SHA-256 inventory](delta-switch.tsv) covers 69 edited Lean
files, the layout and 20 notes. No module was added or removed.
25 modules rename declarations. The other 44 update references
or documentation.

Both source roots build with Lean 4.34.0, retaining the same
warnings about deprecations and unused variables. Comparing the two `SSA` environments after
renaming gives a bijection on **35,599 declarations in 884 modules**.
All types and all 9,626 definition bodies agree structurally,
ignoring metadata and bound variable names. This comparison
includes universe parameters and binder kinds. It does not compare
theorem proof terms.

Of the 115 changed constant names, seven are generated matchers.
The public map covers the other **108**. Silmaril provides 13
abbreviations and 95 theorem aliases pointing directly to the
earlier releases. With the shared constants translated to their
public names, the Lean kernel checks all 108 types and all 13
predicate bodies for definitional equality with the pinned source.

## Check the public release

The [table check][audit] verifies both the complete types and the
direct references to earlier constants, including theorem bodies.
It rejects missing, duplicate or unlisted names. The following
commands use only the public repository and its pinned dependencies.

```sh
m=Silmaril.SSA.KrishnaswamiSwitch.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/Switch.lean
lake env lean --run tests/ssa/krishnaswami/SwitchAudit.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 KrishnaswamiSwitch
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiSwitch/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiSwitch/Conc/Defs.lean
[conc]: ../../../Silmaril/SSA/KrishnaswamiSwitch/Conc/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiSwitch/Std/Thms.lean
[ra]: ../../../Silmaril/SSA/KrishnaswamiSwitch/RA/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/Switch.lean
[audit]: ../../../tests/ssa/krishnaswami/SwitchAudit.lean
