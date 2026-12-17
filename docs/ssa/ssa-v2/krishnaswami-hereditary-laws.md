# Using hereditary total safety in the SC calculus

[**Neel Krishnaswami**][notice] proves these laws in *ssa-v2*,
`notes/concurrent/total-runs.md` §10.7 and `lean/SSA/SC/` at
`591017e03a909f2d0ec8b767a7da46ed71f07c9d`. He builds on his earlier hereditary
closure (T⇓) and proves its node rules, its safety interfaces and its
standard typing corollaries. Silmaril supplies the versioned imports,
proof layout, [clients][client] and [checks][audit].

**To transfer hereditary validity across an equation on runs**, import
[`Silmaril.SSA.KrishnaswamiHereditaryLaws.Thms`][api].

1. Apply `SSA.SC.Std.CDerOn.totCl_std` to a derivation for the right-hand
   region. For a label use `CDerOn.totCl_std_lab`. Supply `hU`, which
   requires uniformity of the standard pool whenever the allowed rules
   include `fixUnif` at either flag.
2. Use `SSA.SC.CEqRegRuns.totCl` with the region equation and the
   hereditary validity from step 1. Both regions have the same entry
   assertion. The exit contract (stoup) used for validity can differ
   from the one used for the equation.
3. For partial validity on runs, apply the `forget` field of
   `SSA.Ref.scRunsTotClSafety` at the environment and, for a label,
   its argument.

The [allocation client][client] transports an observation postcondition
from `exit 7` to a program that allocates, reads and frees a cell.
The equation has a stronger exit contract recording the value 7.
The proof exhibits an initial holding satisfying the precondition and
uses a rule set excluding `fixUnif`. The other clients validate a label
in both modes, recover an arbitrary framed part with its names at
exit, and fold a child’s stop with a nonempty postcondition. The stop
post grows with the reservation and requires an empty lockset.

## Which safety judgement?

[Hereditary closure][closures] allows refinement of a prefix under a
supported continuation at each stage. It also requires validity on
runs. `SSA.SC.SafePTCl` fixes one ceiling and lockset. The safe clause of
`SSA.Ref.scTotCl T` quantifies over every ceiling and lockset the
holding’s observation allows.

**The meaning of a judgement is unchanged at this revision.**
Decision 76 proposes T⇓ for total typings. The [standard corollaries][std]
project threadwise total validity from `CDerOn.sound_std`, then embed it
in T⇓. Hereditary validity is not the induction hypothesis in that proof.

In §10.7 (P6), Krishnaswami explains that the existing
`Safety.Moded.ToRuns` would also demand the old threadwise judgement at
the total mode. The moded interface gives only the map to partial
validity on runs. The author does not prove that `ToRuns` obligation
or apply `CDerOn.soundIn` to this interface. The [pointwise
separation][pointwise] concerns individual trees and parts. This port
makes no further impossibility claim about derivable judgements.
Krishnaswami adds the [closed SC scheduler theorem for T⇓ (P7)](krishnaswami-hereditary-end.md) at
`2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. Its seven source files
and Silmaril’s independent results are separate from this increment.

## Laws and hypotheses

| Source and API | What to supply |
| --- | --- |
| [Pool unfolding (P1)][pool] | `SSA.SC.Pool.TotCl.fold` takes one total unfolding with hereditary continuations, return and stop posts monotone in the reservation, W1, persistent actions, equivariance of machine and invariant semantics, and no invention of names. It **derives** the required run validity from the unfolding. |
| [Pool consequence and framing (P1, P4)][pool] | `weaken` enlarges the reservation and weakens both posts along inclusions. `conseq` compares them at the same reservation. With empty stop post, `frame` requires W1, equivariant invariant semantics and a join. `names` requires W1 and support of the initial part. `forget_names` also needs equivariance and support of the tree and reservation-independent return post. Its conclusion records support at exit. |
| [Calculus layers (P5)][laws] | `SSA.SC.SafePTCl.frame` frames a holding. In `SSA.Ref`, `scTotCl_knMono`, `_ret` and `_cons` require no additional model laws. `_frame` requires W1. `_forget_names` requires W1 and equivariance. W1 says a join takes the union of supports. |
| [Composition and nodes (P5)][laws] | `scTotCl_seq`, `_loopT`, the operation, observation, thread and lock clauses require equivariance, no invention, W1 and local actions. `_opAt` and `_op` require valid specifications. `_newlock`, `_acquire` and `_release` require a proof of the total-mode premise. |
| [Safety objects][safety] and [inclusions (P6)][inc] | `SSA.Ref.scTotClSafety` and `scRunsTotClSafety` use the four model laws and valid specifications. `scTotCl_validReg_cl` and `scTotCl_validLab_cl` embed threadwise validity. Run-equation transport uses the four laws. |

The [earlier closure laws][closures] supply `TotCl.bind` and
`TotCl.dagger` (P2, P3). The fork proof uses `bind` for the child and
`fold` at its stop. The ordinal construction and the
[pointwise closure laws][pointwise] keep their earlier owners.

## Source correspondence

The [delta][delta] from `773b180849813a2c6b48645439f8c85c8ed5727a`
lists the Git blobs of the changed paths and SHA-256 digests for the
Lean sources and the cited note. The Lean tree at the new revision is
`641217ad675b3237012f13c974c534cbc6371ef6`. The only Lean changes are
four new files and four new imports in `lean/SSA/SC.lean`. The
[umbrella][api] implements those imports as an increment to the library.
The [name map][names] lists all **31 theorems and 3 definitions** by
source and public owner. Their public names are unchanged.
`supports_actPostCl` remains a private proof helper.

The author’s `SafeDTF` and `SafeDTot` here use Silmaril’s `SafeDTFRev`
and `SafeDTotRev`. Calculus types use `SSA.Designated` and the lifted
operation and safety interfaces use `SSA.Specified`. The standard
corollaries use the [partial-only read-only rule][ro] in
`SSA.V60339516.Ref.CDerOn` and the effects in `SSA.Vff77e904.SC.Std`.
There is no new judgement, rule instance or assumption of unrestricted
uniformity. See [current coverage](current.md) for later work.

## Reproduce

```sh
m=Silmaril.SSA.KrishnaswamiHereditaryLaws.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/HereditaryLaws.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/HereditaryLawsAudit.lean
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 4 KrishnaswamiHereditaryLaws
LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiHereditaryLaws/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiHereditaryLaws/Std/TotCl/Thms.lean
[pool]: ../../../Silmaril/SSA/KrishnaswamiHereditaryLaws/Thread/PoolTotClLaws/Thms.lean
[laws]: ../../../Silmaril/SSA/KrishnaswamiHereditaryLaws/Conc/TotClLaws/Thms.lean
[safety]: ../../../Silmaril/SSA/KrishnaswamiHereditaryLaws/Conc/TotClSafety/Defs.lean
[inc]: ../../../Silmaril/SSA/KrishnaswamiHereditaryLaws/Conc/TotClSafety/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/HereditaryLaws.lean
[audit]: ../../../tests/ssa/krishnaswami/HereditaryLawsAudit.lean
[closures]: krishnaswami-total-closures.md
[pointwise]: krishnaswami-total-routine.md
[ro]: comparisons/krishnaswami-partial-ro.md
[delta]: delta-hereditary-laws.tsv
[names]: hereditary-laws-names.tsv
