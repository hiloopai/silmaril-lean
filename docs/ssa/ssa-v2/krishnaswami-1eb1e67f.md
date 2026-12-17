# Neel Krishnaswami’s SSA-v2 through 1eb1e67f

Use [`Silmaril.SSA.KrishnaswamiCurrent.Thms`][current] for the
current collection or [`Silmaril.SSA.Krishnaswami1eb1e67f.Thms`][pin]
to pin this edition. [**Neel Krishnaswami**][notice] wrote *ssa-v2*,
including the proofs and the notes. Silmaril supplies the public
headers, name translations and [comparison][audit].

**Choose the rule table and the meaning of total typing together.**
A theorem with the same short name can make a different assertion
in another edition. The [earlier collection](krishnaswami-2cf150ea.md)
keeps its old imports and checks.

To inspect the statements in Lean, start a file with

```lean
module

import Silmaril.SSA.KrishnaswamiCurrent.Thms

#check SSA.Vf103e7f4.SC.Std.CDerOn.sound_std_totCl
#check SSA.V029ee33c.Ref.CDerOn.roInvTot
#check SSA.SC.Pool.LeRet.unif_infs_split
```

## Which soundness theorem?

In both editions the standard theorem needs full pool uniformity
at every flag enabling `fixUnif`. Excluding that rule at both flags
suffices. The restricted rule `fixUnifN` may remain enabled.

| Source | Total typing in the standard SC judgement | Read-only invariant rule |
| --- | --- | --- |
| `f103e7f4` · 112 rules | The default is threadwise, indexed by levels. A second induction gives hereditary validity (T⇓) without assuming local termination. | Partial only. A semantic inference for total validity still requires fitting starts. |
| `1eb1e67f` · 113 rules | The default is hereditary. Each recursive stage asks for a smaller witness at parts admitting a fitting start. At other parts the tree must be supported by the known names. | Partial `roInv` requires a lockset-free invariant. Total `roInvTot` requires every original exit to ignore the lockset. Its invariant may depend on the lockset. |

At `f103e7f4`, a local tree valid in T⇓ has a permissive
threadwise total triple **if its input admits a start**.
Fork-first and fork-past only use that case. At an impossible
part even the bottom tree can satisfy T⇓. See
[Krishnaswami’s five changed signatures](krishnaswami-local-ends.md)
and [Silmaril’s local region with fitting and impossible inputs](comparisons/fitting-local-total.md).
The [client][client] recovers this earlier T⇓ from a **113-rule**
total label derivation. Exclude `roInvTot` at `false` and `fixUnif`
at both flags. Silmaril’s `SSA.V029ee33c.Ref.CDerOn.toPrevious`
gives the 112-rule derivation. Apply Krishnaswami’s
`SSA.Vf103e7f4.SC.Std.CDerOn.sound_std_totCl`.
Silmaril’s `SSA.StartedTotal.validAt_of_legacy` then gives
the later T⇓ at every environment and label argument.

At [`1fa142a6`](krishnaswami-total-mode-sc.md), apply
`SSA.TotalMode.SC.sound_std` and `SSA.TotalMode.SC.sound_std_lvl`
to the **same** 112-rule derivation to get the two readings.
Use `SSA.TotalMode.SC.Sem` explicitly. Field notation on the
shared judgement type can select an earlier definition.

At `5f8fd950` the fitting-start condition moved inside the
[definition of T⇓](krishnaswami-started-total.md).
At `99f14096` the hereditary inference lost the all-starts
premise. On [Silmaril’s example](comparisons/no-start-ro.md), the
same strengthened contract now holds. The two earlier closures
both reject it. The difference occurs at an impossible input.
The [SC judgement and scheduler at `933cfb5a`](krishnaswami-started-sc.md)
use the guarded definition with the **112-rule** derivation. At
`029ee33c` the inference became a [separate rule](krishnaswami-ro-tot-generic.md).

In [the 113-rule SC calculus](krishnaswami-ro-tot-sc.md)
at `8d3c3398` the plain source names `reg_valid`, `lab_valid`,
`eqReg_pool` and `ctxEq` use hereditary premises in the laws.
The corresponding `_lvl` theorems retain determinacy and exclude
`roInvTot` at `false`. The two pointwise T↓ corollaries (R9)
also exclude that rule. The [equation-to-effect rules](krishnaswami-eq-effect.md)
use the **equation’s** flag in both editions. The older segment
proofs have separate exclusions.

### Which contexts does the equation test?

`SC.CtxEqAt` compares both plugs in every region context admitted
by `Ref.CCtxDer`. It requires equal scheduler outcomes and no
faults on either side, for each admitted input and compatible
frame. The context’s side derivations use the selected rule
table. A change there can change the predicate’s **body** even
when its arguments are unchanged.

| Rule table at the source pin | Context predicate in Silmaril |
| --- | --- |
| `2cf150ea` | [`SSA.V2cf150ea.SC.CtxEqAt`](../../../Silmaril/SSA/KrishnaswamiLift/SC/Conc/EraseLayers/Defs.lean) |
| `a743ddf4` through `933cfb5a` | [`SSA.Va743ddf4.SC.CtxEqAt`](../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Conc/EraseLayers/Defs.lean) |
| `029ee33c` through `1eb1e67f` | [`SSA.V029ee33c.SC.CtxEqAt`](../../../Silmaril/SSA/KrishnaswamiRoTot/SC/Conc/EraseLayers/Defs.lean) |

Silmaril’s [earlier adapter](../../../Silmaril/SSA/KrishnaswamiLift/SC/Conc/EraseLayers/Defs.lean)
transfers equality from the preceding calculus. The reverse transfer
assumes `¬ R false .roInv`. The
[dependency check](../../../tests/ssa/cumulative/README.md#which-statements-depend-on-a-changed-context-rule)
shows why the adapter cannot stand in for a versioned name.
It also checks the separate standard and RA results concerning
pools with holes, whose statements need not use `CtxEqAt`.

For example, `Ref.CDerOn.ctxEqAt_thr` takes a region equation at
`true` derived with rules `R` and tests contexts derived with
rules `R'`. Compare the [earlier signature][ctxBefore] with
[Krishnaswami’s revision][ctxAfter]. Once the equation flag is
available to the effect rules, this theorem excludes both
`eqEffectReg` and `eqEffectLab` at `true` **in both sets of
rules**. The [113-rule version][ctx113] retains these conditions.
Each set has its own `acquire1` premise. The conditional
law, determinacy and uniformity premises at `true` concern `R`.
These restrictions belong to this route to typed contextual
equality. The standard scheduler theorem below has its own premises.

## Closed programs

### Two corollaries in the 112-rule calculus

Krishnaswami changes the equation-to-effect rules at `a743ddf4`.
At `48b69ab8` he removes one unused premise from each of two
closed results. [Both revisions](krishnaswami-eq-effect.md#closed-programs)
are available in **`SSA.Va743ddf4`**.

| Name before the suffix | Conclusion |
| --- | --- |
| `SC.Std.CDerOn.run_tripleTotal_below_std` | A **total** SC scheduler triple on the left of an equation, from total typing on the right |
| `RAV.run_triple_std` | A **partial** RA triple for the typed region |

Append `_noUnif` to either name if the rules exclude `fixUnif`
at both flags. These forms allow partial `roInv` and `fixUnifN`.
The earlier `_noRo` forms still take a second explicit argument
excluding `roInv` at both flags. The [client][client] checks
that the remaining arguments and conclusions agree.

The six note corrections through `855e16a9` leave the Lean
tree of `48b69ab8` unchanged. In particular, the revised
T1r–T4r statements use runs. The earlier restrictions on the
equation flag in the segment proofs do not apply to T4r.

### Total triples from hereditary validity

- **Sequential consistency (SC).** From a derived equation at
  either flag and a total typing of the right-hand region at the
  same precondition, obtain a total scheduler triple for the
  left-hand region. The equation and the typing may specify
  different exits.
- **Non-atomic release–acquire (RA).** At
  [`1fa142a6`](krishnaswami-ra-total-mode.md),
  `SSA.TotalMode.RAV.sound_ra_std` interprets total typing by
  SC hereditary validity after erasure. The native
  `SSA.TotalMode.RAV.run_tripleTotal_std` still uses the level
  proof. At [`933cfb5a`](krishnaswami-started-ra.md),
  Krishnaswami derives a native RA total triple from hereditary
  validity, preserving the frame and checking the exit at the
  main thread’s view. See also [Silmaril’s independent proof](comparisons/native-ra-total.md)
  for both earlier lower closures.

In each standard total theorem, every admitted heap must satisfy
the precondition with empty thread resources, top ceiling and no
held levels. The exit returns this observation separated from the
result assertion. The conclusion excludes faults, infinite runs
and deadlock. The semantic end theorem alone needs no uniformity
hypothesis. [Atomic operations and CAS](current.md#releaseacquire-and-cas)
have their own guarantees.

**One rewrite, two scheduler guarantees.** The [paired client][client]
disables `fixUnif` at both flags. In the later edition,
apply `CEq.sound_std` to the equation and `CDerOn.sound_std`
to the typing. `CEqRegRuns.totCl` transfers the right-hand
region’s hereditary validity to the left. Feed that single
proof to `scTotCl_run_tripleTotal_std` and
`scTotCl_run_tripleTotal_ra`. The standard heap discharges
the RA theorem’s nonblocking premise. This gives both triples
without deriving a total typing of the left-hand region or
equating the two schedulers’ sets of observations.

### What carries over to compare-and-swap?

The [113-rule RA guide](krishnaswami-ro-tot-ra.md#which-rule-sets-are-allowed)
lists the restrictions for each interpretation. The plain non-atomic total theorem allows
both invariant rules. Its level counterpart excludes `roInvTot`
at `false`. The atomic stage theorems exclude **both** invariants
there and both equation-to-effect rules at both flags.

In [Krishnaswami’s single CAS example][cas], `casOnce_der` gives
a typing in either mode. `casOnce_run` and `casOnce_er_run`
give **partial** triples, with and without the ghost step.
`casOnce_returns` and `casOnce_er_returns` exclude faults and
restrict any return to unit or the integer 1. Neither asserts
termination or success of the comparison. See the
[ledger on atomic actions](current.md#releaseacquire-and-cas)
for the order guarantees and independent protocols.

The [RA name table](ro-tot-ra-names.tsv) selects
`SSA.V029ee33c` except for
`SSA.V8d3c3398.RAV.run_triple_std_ofLaws_lvl`.
Its earlier name, `SSA.V029ee33c.RAV.run_triple_std_ofLaws`,
is still available. Both use level hypotheses to give a
partial triple.

## What F0 proves about uniformity

At [`dc3d3179`](krishnaswami-unif-prefix.md), Krishnaswami
proves a bound on disclosure by one round. If the pool gives a
reserved name outside a support of the initial target pool,
an earlier label must have named it without giving it. For the
next contact, that label occurs in the chosen history. For the
last record of an admissible probe sequence, it can also occur
among the preceding probes. One history works for all these
tests. An untouched table entry can already contain the
name and put it outside the scope of the bound. This **S2 in
refinement §4.15** is distinct from
[S2 on weakening in the base calculus](current.md#remaining-proof-questions).
The same release defines a lazy observer, proves naming and
confinement results, and assembles an infinite marked run from
suitable finite segments.

The [F0 statements and examples](krishnaswami-unif-left.md) are
in `SSA.SC.Pool`. Consider a loop whose feedback value is mapped by `τ`. Assume
`UnifHypR`, forward refinement of each related body after mapping
its result, a supported input in the invariant, and a fitting
named start. The map has a support. It need not preserve the
names of each feedback value.

- If a finite prefix reaches a pool **without the loop thread**
  from which infinitely many marked moves are possible, some
  finite loop cutoff has this observation. The projected loop
  has it too, by `LeRet.unif_infs_of_left`.
- From the infinite observation alone, `LeRet.unif_infs_split`
  gives a disjunction. Either the projected loop has that
  observation, or the source admits an infinite marked run
  throughout which the loop thread is present. Presence does
  not mean the thread takes infinitely many steps.

The [round readings](krishnaswami-pool-rounds.md),
[thread colours](krishnaswami-pool-colours.md),
[sequence of marked moves](krishnaswami-sys-seq.md) and
[liberal environment](krishnaswami-pool-liberal.md) describe
other parts of the argument. F0 uses neither the lazy
environment nor an assumption that the projected value retains
all names. It settles **one direction of one observation**.
Full standard uniformity, including persistent-thread and
divergence cases, remains open at this pin. See the
[independent sufficient conditions and their limits](current.md#uniformity-and-loop-simulation).

## Declaration coverage

The pinned Silmaril import exposes **3,201 theorem headers in
100 families**. The transitive axiom check traverses 134,538
entries including 95,600 theorems in 7,604 SSA and proof
modules. The smaller source counts below count names by edition.
The kernel comparison checks each signature and the supported
definition values. Theorem proofs are replayed separately.

The two [effect-transfer pins](krishnaswami-eq-effect.md) each cover
911 modules, 20,308 distinct public names with source ranges,
3,214 definition values, 226 generated rule declarations and
384 additional helpers. Their separate [inventories][audit] distinguish
the two replaced signatures even though the counts are equal.

| Source inventory | `f103e7f4` | `dc3d3179` | `1eb1e67f` |
| --- | ---: | ---: | ---: |
| SSA modules | 916 | 926 | 927 |
| Distinct public names with source ranges | 20,386 | 20,625 | 20,637 |
| Definition values among those names | 3,226 | 3,276 | 3,277 |
| Indexed derivations, steps and their constructors | 226 | 228 | 228 |
| Further dependencies after expansion | 384 | 386 | 386 |

From `f103e7f4` to `1eb1e67f`, 161 ranged signatures and 16 ranged
definition values change. There are 270 new spellings and 19
retired ones. These are structural differences in expanded
expressions. A change of name need not change a proposition.
Inserting `roInvTot` also changes constructor order and the
generated eliminators of `CRule`. The lazy state adds
`LzSt.casesOn` and `LzSt.rec`. The separate inventory for
`dc3d317947fdbd82d63c40be66322a379f4c297c` excludes the definition
and 11 theorems added for F0. The [audit][audit] specifies the kernel comparison,
the separate proof checks and the limits on elaborator and
external library names.

| Git object | Earlier edition | Later edition |
| --- | --- | --- |
| Commit | `f103e7f4d8610c940e6caaf04c34d377ca9d05e1` | `1eb1e67f1527e94652b69e5cc936b85c4a3e0011` |
| `lean/` | `101f87d7a25ec8ca583e84a8331f8a26674ff4df` | `582b184ce1b542fbfa1bd39c51afd0fbb366ac89` |
| `notes/` | `a46cf7e5c3ba3dc5a464c390faf6082f3187b211` | `82a17ed6c2ea76f07a020d07881420d8cb271d32` |

## Reproduce the public checks

From the Silmaril root, run

```sh
t=tests/ssa/cumulative
m=Silmaril.SSA.Krishnaswami1eb1e67f.Thms
lake build --wfail "+$m" +Silmaril.SSA.KrishnaswamiCurrent.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false "$t/Current.lean"
lake env lean -DwarningAsError=true -DautoImplicit=false --run "$t/Closure.lean" joint-1eb1e67f
lake env leanchecker --fresh "$m"
```

Only `propext`, `Classical.choice` and `Quot.sound` are permitted.
The [two-toolchain comparison][audit] additionally requires the
original source at each pin. Both use Lean `v4.34.0` and Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. Silmaril uses
Lean `nightly-2026-11-05` and Mathlib
`569134c2fc750d92baa85d50cd925a7e20a93dd2`.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[pin]: ../../../Silmaril/SSA/Krishnaswami1eb1e67f/Thms.lean
[audit]: ../../../tests/ssa/cumulative/README.md
[client]: ../../../tests/ssa/cumulative/Current.lean
[ctxBefore]: ../../../Silmaril/SSA/KrishnaswamiLift/SC/Conc/EqTEqCtxR/Thms.lean
[ctxAfter]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Conc/EqTEqCtxR/Thms.lean
[ctx113]: ../../../Silmaril/SSA/KrishnaswamiRoTot/SC/Conc/EqTEqCtxR/Thms.lean
[cas]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/Atomic/StageExample/Thms.lean
