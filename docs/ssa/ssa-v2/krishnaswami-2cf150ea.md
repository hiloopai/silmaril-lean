# Neel Krishnaswami’s SSA-v2 through 2cf150ea

Import [`Silmaril.SSA.Krishnaswami2cf150ea.Thms`][joint] to use
the historical calculi and the closed hereditary scheduler theorem
in one file. **The import preserves several versions of the rules.**
The [strict comparison](#declaration-coverage) matches 20,301
public names with source locations, 226 generated rule declarations
and 384 further dependencies. The [client][client] uses the joint import to transfer a
total scheduler guarantee across a typed equation.

[**Neel Krishnaswami**][notice] wrote *ssa-v2*, including the
calculi, the proofs and the manuscript. Silmaril supplies the joint
import, adapters, [client][client] and [declaration audit][test].
See [current coverage](current.md) for independent results.

| Frozen source | Git object |
| --- | --- |
| Commit | `2cf150eaba886f3be0bd3ebb420418dd3dac3aef` |
| `lean/` | `5c9dc77a1bb84fab0cc336793da73520e7cbdd35` |
| `notes/` | `e748c861f2247791e2f093d964042e33e8e04417` |

## From a typed equation to a total scheduler triple

The region [client][client] starts with an equation of closed regions `r`
and `r'` and a total typing of `r'` at the same precondition.
The equation can use either flag. Its exit contract can differ from
the one in the typing. The following names are relative to `SSA`.

1. [`V60339516.SC.Std.CEq.sound_std`](comparisons/krishnaswami-partial-ro.md)
   gives the equation on runs. For the equation and the typing,
   require full pool uniformity if the rule set enables `fixUnif`
   at either flag. Excluding that rule suffices.
2. [`SC.Std.CDerOn.totCl_std`](krishnaswami-hereditary-laws.md)
   gives hereditary validity of `r'` from threadwise total safety.
   `SC.CEqRegRuns.totCl` transfers this validity to `r`.
3. [`SC.Std.scTotCl_run_tripleTotal_std`](krishnaswami-hereditary-end.md)
   gives a total triple for the actual scheduler. Each initial heap
   must satisfy the precondition with empty thread resources, top
   ceiling and no held levels. The exit contract separates that
   observation from the result assertion. The frame is preserved.
   Faults, divergence and blocking are excluded.

For the last step alone, **hereditary validity suffices**. It does
not require syntactic derivability or uniformity. The general pool
theorem requires W1, persistent actions, equivariance, no invention,
equivariance of formula satisfaction, no empty defined step and a
supported postcondition. The general region theorem obtains
persistence from action locality. The standard theorem supplies the
machine hypotheses.

The label client starts from the **preceding** rule table. It disables
`roInv` at the typing flag to use `CDerOn.ofPrevious` and disables
`fixUnif` at either flag. The resulting hereditary label validity
requires no extra assertion about uniformity.

## Which totality relation?

Use the numbering of `notes/concurrent/total-runs.md` §10.
The equations and the default semantics of total typing are
separate choices.

| Reading | What the proofs establish |
| --- | --- |
| Threadwise total safety, `scTot` | Still the meaning of total typing in the standard soundness induction at this cut. [Whole-lock acquisition](krishnaswami-step2.md) can contribute nonblocking. The [revised invariant rule](comparisons/krishnaswami-partial-ro.md) concludes partial typing only. |
| Pointwise lower closure T↓, `scTotBelow` | At a fixed input and reservation, one upper tree must work for all allowed ceilings and locksets. Another input may use a different tree. [Equation transfer, frame and closed triples](krishnaswami-total-routine.md) hold. [Separate total witnesses](comparisons/same-token-union.md) need not give one upper tree for a union of inputs, even with identical tokens. |
| Hereditary closure T⇓, `scTotCl` | Decision 76 selects this meaning. [The stage relation](krishnaswami-total-closures.md) admits refinement of a prefix under a supported continuation. [The safety laws](krishnaswami-hereditary-laws.md) cover the nodes, frame, sequencing and decreasing iteration. [P7](krishnaswami-hereditary-end.md) proves the closed end theorem. |

In P7, first replace a thread justified by refinement and use
`sound_all` to compare the pools. When all threads have step
justifications, progress follows from the waits and levels invariant.
A step decreases the multiset of stages, even if it creates a child.
`GoodCl.quiet` uses a still environment with no held cell. It
does not assert that open total programs cannot get stuck.

**P6 is a different obligation.** The two standard typing
corollaries first apply the existing soundness theorem. The older
`ToRuns` asks for threadwise total safety, which is stronger than
hereditary validity. A direct induction at T⇓ needs the appropriate
determinacy and law premises, especially for discard, fork-first
and fork-past. Also distinguish [full equational uniformity](current.md#uniformity-and-loop-simulation)
from the proved rule with a name premise.

In the [later author source](current.md#direct-hereditary-soundness)
`aa55df56` proves hereditary determinacy and discard. At `f103e7f4`
Krishnaswami proves enough local termination for both fork laws
by considering only parts with a fitting start. The enabled-rule
uniformity guard remains. The [independent pool proof](comparisons/hereditary-end.md)
rules out autonomous divergence after finite interaction with
a named observer. It allows observer moves to continue indefinitely.

### What the closed theorem leaves open

- **Read-only invariance (§10.5).** [Silmaril’s G1 client](comparisons/total-closure-bounds.md)
  recovers the exact post at T↓ and T⇓. A held level missing
  from the obligation token gives a different counterexample
  to unrestricted strengthening for both. The positive theorem
  with `HeldInv` takes T↓ as its premise.
  [Without fitting starts](comparisons/no-start-ro.md), even
  an exit that ignores the lockset can fail. A return test
  on those inputs suffices for both lower closures.
- **Acquisition and sequencing (§10.2).** A [common ceiling and
  common post](comparisons/equal-ceiling-union.md) do not ensure
  one upper tree over two inputs. The proposed X5(c) would have
  to rule out every upper tree at one input. Its formula admits
  two kinds of lock payload. This disjunction is unavailable in
  the standard grammar.
- **Release/acquire (§10.8).** Erasure lets a judgement use
  T↓ or T⇓ on the SC side. The [native RA total theorem](krishnaswami-ra-end-runs.md)
  at this pin uses threadwise totality of the program itself.
  Silmaril's [independent proof](comparisons/native-ra-total.md)
  excludes divergence and deadlock on the native non-atomic RA
  machine from either closure. It requires the closed entry, the
  full obligation back and nonempty outcomes for defined actions.
  The owned input must be current for the framed total triple.

## Source history

After [`60339516`](comparisons/decisions-60339516.md), five commits
change the Lean tree. On each adjacent pair the types and the
definition bodies of common source names agree, ignoring metadata
and local binder names. Counts include generated declarations.

| Commit | Imported source modules | New names | Author proofs |
| --- | ---: | ---: | --- |
| `1d6c8bd4` | 899 | 13 | [Pointwise closure laws and scheduler](krishnaswami-total-routine.md) |
| `65c6efbd` | 899 | 2 | [Standard partial typing and contextual equality](comparisons/krishnaswami-partial-ro.md) |
| `773b1808` | 900 | 8 | [Change the observer’s heap in one step](krishnaswami-pool-env-heap.md) |
| `591017e0` | 904 | 48 | [Hereditary laws and typing corollaries](krishnaswami-hereditary-laws.md) |
| `2cf150ea` | 911 | 53 | [Hereditary end theorem](krishnaswami-hereditary-end.md) |

The intervening manuscript revisions include the [common-post
correction and decision 76](current.md#which-source-files-changed).
In refinement §4.15 the dependency calculation at `65c6efbd`
reproduces **104 modules** used only on the older reading. That
checkout has 899 source modules. The note’s total of 892
matches the earlier tree at `ddf4dcc1`. The [observer proofs](krishnaswami-pool-script.md)
and one-step heap change do not by themselves discharge full uniformity.

## Declaration coverage

The source import closure contains 911 modules, including the root. Lean reports 36,703
constant occurrences and 36,052 distinct names, including private
and generated declarations. The public comparison selects names
with a compiler source range and no internal component. This yields
20,309 occurrences of **20,301 distinct names**. Eight theorem
names occur in two files. Both occurrences are checked.

The earlier [`1d6c8bd4` release](krishnaswami-total-routine.md)
adds 13 theorems in three modules after `60339516`. It leaves
35,928 common source types and 9,710 definition bodies unchanged.
The joint import passes a **separate** comparison against the full
earlier source. Both tests use the same target names.

| Source inventory | `1d6c8bd4` | `2cf150ea` |
| --- | ---: | ---: |
| Occurrences with source locations | 20,223 | 20,309 |
| Distinct names | 20,216 | 20,301 |
| Definition values | 3,206 | 3,211 |
| Additional generated rule declarations | 226 | 226 |
| Further generated dependencies | 384 | 384 |
| Type or value mismatches after translation | **0** | **0** |

At `2cf150ea` the 20,301 names comprise 14,800 theorems,
3,211 definitions, 492 inductives and 1,798 constructors.
The compiler assigns no source locations to the generated
`Ref.CDerOn` and `Ref.CStep` inductives or their constructors.
The comparison checks both inductives, the constructor order and
the 112 types in **each** table. Within each pin the kernel names
for all ranged declarations and both rule tables are public and
distinct.

### Which names changed?

The [four groups of adapters][names] provide 478 names at
`SSA.V2cf150ea`. Of those, 411 had a direct difference in type
or definition value under the earlier translation. Another 67
depended on such a difference. These counts describe what the
adapters resolve.

| Under `lean/SSA/` | Direct differences | Further dependents |
| --- | ---: | ---: |
| [Generic/Calculus/Conc](krishnaswami-lift-generic.md) | 208 | 47 |
| [SC/Conc](krishnaswami-lift-conc.md) | 78 | 19 |
| [SC/Std](krishnaswami-lift-std.md) | 81 | 1 |
| [RA, including atomic stages](krishnaswami-lift-ra.md) | 44 | 0 |

For example, `Ref.CCtxDer.caseL` now takes the partial-only
derivation table in `V60339516.Ref.CDerOn`. The type of
`CCtxDer` alone does not identify that choice. Likewise,
`Ref.CJudg.Gen` and `.Follows` have the same types under
both presentations, but their bodies select different tables.
The strict check compares constructors and definition values.

The [translation table][names] maps to **kernel names**. The longest
matching prefix wins. At this pin 11,966 ranged names keep their
spelling and 8,335 use different names. Some declarations also
need an adapter.

- [`NamedThrModel` and `OverErasure`](krishnaswami-erasure.md)
  reproduce the records with parent fields. Earlier consumers take
  the flat versions. The client checks the types of all four round-trip theorems.
- `V2cf150ea.SC.Pool.ValidRuns.rounds` restores the later implicit
  argument order. `V2cf150ea.Ref.sat_poolS_iff` specializes the
  four-clause test at the whole-share effect algebra. Both apply
  Krishnaswami’s earlier proofs.

Of the 20,301 translated types, 19,885 compare equal as
expressions and 416 require kernel definitional equality. Of the
definition values, 2,150 compare equal, 1,060 require definitional
equality and one additionally translates the registered syntax
tag of `lg_simp`. The client invokes this tactic.

### Generated dependencies and limits

A matcher with the same name can select a different case in a
proposition. The [exporter][checker] expands internal SSA constants
and matchers with bodies in **types as well as values**. Six ranged
types use these helpers, including `Ord.Example.derLoop`. All six
match by definitional equality. After expansion, 61 types use
`Comp.rec` and 501 definition values directly reference 250
generated names outside the ranged declarations and rule tables.

Following all remaining SSA references recursively gives **384**
additional names at each pin. The comparison checks their types,
all 261 definition values and all 80 recursors including their
reduction rules. Of the 43 theorem types, four generated equation
lemmas are checked in proof modules. The [negative controls][controls]
exercise a constructor field, implicit argument, private bound,
match pattern and a change two definitions away from a theorem.

**Proofs are checked independently.** The comparison does not require
identical theorem bodies or claim identical elaboration. At this pin
the ranged names include 25 parser descriptors. Another 69 private
descriptors and 29 internal macros, elaborators and related declarations
are outside the public inventory. The [seven translations of external
names][limits] are assumptions about the pinned Lean and Mathlib
libraries. The comparison follows SSA dependencies only.

The [joint audit][closure] checks public access to 2,924 theorem
headers in the [79 frozen families][families]. It follows dependencies
through the SSA headers and proof modules, including private proof
bodies. This larger historical import contains 129,513 constant
occurrences, including 92,508 theorems, in 7,082 SSA modules.

## Reproduce

```sh
m=Silmaril.SSA.Krishnaswami2cf150ea.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/cumulative/Client.lean
lake env lean --run tests/ssa/cumulative/Closure.lean joint
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

The [two-toolchain instructions][test] reproduce the source comparison
at both commits. The original Lean 4.34.0 build reports
124 warnings, chiefly about renamed lemmas for conditional expressions.
The Silmaril build treats warnings as errors.
The only permitted transitive axioms are
`propext`, `Classical.choice` and `Quot.sound`.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[joint]: ../../../Silmaril/SSA/Krishnaswami2cf150ea/Thms.lean
[client]: ../../../tests/ssa/cumulative/Client.lean
[test]: ../../../tests/ssa/cumulative/README.md
[names]: ../../../tests/ssa/cumulative/names.tsv
[checker]: ../../../tests/ssa/cumulative/Declarations.lean
[controls]: ../../../tests/ssa/cumulative/regression.py
[limits]: ../../../tests/ssa/cumulative/README.md#limits
[closure]: ../../../tests/ssa/cumulative/Closure.lean
[families]: ../../../tests/ssa/cumulative/families.txt
