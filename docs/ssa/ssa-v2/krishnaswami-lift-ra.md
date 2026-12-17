# RA typing, erasure and adequacy with the revised SSA rules

[**Neel Krishnaswami**][notice] wrote these 44 theorems in *ssa-v2*.
At `2cf150eaba886f3be0bd3ebb420418dd3dac3aef` they apply to a calculus
in which whole-lock acquisition has its own effect and read-only
invariance is a partial-mode rule.

Import [`Silmaril.SSA.KrishnaswamiLift.RA.Thms`][all]. For each
[name in the table][names], replace the leading `SSA.` with
`SSA.V2cf150ea.`. Earlier declarations keep their names and types.
The versioned theorems use the existing machines, judgments and
derivation types. There is no new RA execution relation.

For the SC interpretation used by later RA proofs, see
[guarded SC soundness at `933cfb5a`](krishnaswami-started-sc.md).

## Why unchanged source files need new signatures

All [ten RA files][files] have the same bytes at
`ff77e9047eafd3ef8dc127ac841d28152639861d` and `2cf150ea`.
[Decision 72][step2] gives whole-lock acquisition its own effect.
The judgment and effect algebra are `SSA.Vff77e904.Ref.CJudg` and
`SSA.Vff77e904.Ref.CEffAlg`. [Decision 74][partial] restricts
`.roInv` in `SSA.V60339516.Ref.CDerOn` to partial typings. The
assertion conjoined with the entry and exit assertions must be
lockset-free.

Silmaril reuses Krishnaswami's preceding proofs via the checked
[inclusion `SSA.V60339516.Ref.CDerOn.toPrevious`][translate] in 33 theorems.
The translation keeps the specifications, algebra, axiom table,
enabled rules and judgment. It needs no extra premise on `.roInv`.
In particular, this use of the inclusion needs no reverse translation
and does not identify the two inductive types.

For the other eleven theorems, `rSafe_overT` specializes segment
soundness. The native atomic stage uses the revised effect algebra,
the same inclusion for region and label validity, and the existing
scheduler and erasure proofs. [`casOnce_der`][proof] replays
Krishnaswami's typing constructors directly. The compatibility
proofs, [clients][client] and audits are Silmaril's additions.

## Choosing a theorem

The first column gives the source module under `lean/SSA/RA/` and
links to its public signatures. The [name map][names] gives every
fully qualified name.

| Source and header | Count | Result |
| --- | ---: | --- |
| [Typed][typed] | 1 | `RAV.rSafe_overT` takes a segment meaning at the standard model to RA safety. |
| [SafetyInst][seg] | 2 | `sound_ra_seg` uses segment equality and effects. |
| [SafetyInstRuns][runs] | 3 | `sound_ra_runsSeg` uses equality on runs and segment effects. `rsafe_ty_runsSeg` extracts safety for a typing. |
| [SafetyInstOrder][order] | 3 | `sound_ra_byThread` uses threadwise RA safety and effects on the order. It excludes `.roInv` at both flags. |
| [Adequacy][adequacy] | 11 | Framed partial and total scheduler triples, retention of the original frame at exit, and RA contextual equality. |
| [EraseTyped][erase] | 9 | Erased triples and equality of outcomes before and after erasure. The general machine needs ghost stuttering. |
| [Atomic/RelabelRuns][relabel] | 5 | Relabel a standard program or its erasure into the stage, preserving its partial or total triple. |
| [Atomic/StageSound][stage] | 6 | Region and label validity and partial triples for native stage syntax, including the counting family. |
| [Atomic/StageEraseRun][stage-er] | 3 | Partial triples for the erased stage tree, first with ghost actions and then on the physical machine. |
| [Atomic/StageExample][example] | 1 | `RAV.Atomic.casOnce_der` derives the type of the existing program in either mode with any axiom table. |

The distinctions follow Krishnaswami's decisions 72 and 74 in
`notes/concurrent/invariant-safety.md` §7.12, the interpretations in
`refinement.md` §4.15, and (RA-T1), (RA-T1′), (RA-E) and (R3) in the
RA source modules. The [closed triples on runs][closed] have
a separate proof. The segment triples here require
valid action specifications and effects, the `.acquire1` side
condition, and exclusion of both `.eqEffectReg` and `.eqEffectLab`
at the typing flag. The soundness theorems retain their individual
hypotheses for enabled laws, effects, determinacy and uniformity.
At this pin, `.eqEffectReg` and `.eqEffectLab` take an equation at
flag `false`. Soundness here does not license transfer using
equations at `true`.

The usual `hA1` reads `∀ b, Rl b .acquire1 → 𝓔.NoAcquire1`. If
the rule is enabled, no effect predicate may hold of its effect.
`RAV.ctxEq_thr_std` requires the rule itself to be disabled at both
flags. For the standard algebra, the two guards are equivalent.
The atomic stage algebra satisfies `NoAcquire1` outright. See
[`standardGuard` and `stageNoAcquire1`][algebras] for proofs.
`Ref.CDerOn.sound_ra_byThread` uses order effects and has no
`hA1` premise.

## What is observed?

- [`RPoolTripleV`][triples] quantifies over a starting view and a
  memory split into the precondition and an arbitrary frame. No run
  faults. Each exit has an equivalent outcome with made names fresh
  for any given finite set, a nondecreasing main view, the same frame
  and a local postcondition. The [total triple][over] also excludes
  divergence and reachable deadlock. The closed total segment rule
  includes the observation in its result postcondition.
- [`outR`][out] records a fault or a set of nominal exit outcomes and
  possible divergence. It omits the final view and has no distinct
  deadlock marker. [`Over.CtxEq`][ctx] requires typed fillings and
  compares outcomes after memory erasure in safe contexts with holes.
  The thread-law variants retain separate pool equalities, law
  satisfaction and enabled-rule assumptions.
- The [native stage derivation][example] uses allocation, annotated
  atomic allocation and compare-and-swap. The rules exclude read-only
  invariance and both effect transfers. The scheduler conclusion for
  native stage syntax is a **partial** triple even when the supplied
  derivation is total. The [earlier erasure guide][old] describes the
  possible outputs. These theorems give no claim of branch reachability,
  unrestricted scheduler equivalence or implementation correctness.

The [clients][client] illustrate two uses. `total_erased_stage`
relabels a total **standard** typing after erasure. `erased_cas`
instantiates the **native** stage derivation with an empty axiom
table, and `failure_value` uses the earlier outcome theorem to
show that a failure exit returns `1`. These results share the
existing program, postcondition and machine.

## Check the port

The [public audit][audit] checks the 44 theorem types against the
preceding public declarations after explicit substitutions. It
retains universe parameters, binder names and binder annotations,
and checks unique owners and transitive axioms. The [source check][pin]
additionally verifies the module digests, name locations and the
lowered stage proof script using a local Git store. The type check
does not require that store.

```sh
k=Silmaril.SSA.KrishnaswamiLift.RA.Thms
d=tests/ssa/krishnaswami-lift-ra
make check CHECK_TARGETS="+$k +Silmaril.SSA.KrishnaswamiAtomicErasure.Compatibility.CAS.Thms \
  +Silmaril.SSA.KrishnaswamiStageSound.RA.Atomic.StageSound.Thms \
  +Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Cases.Thms"
for f in tests/ssa/krishnaswami/StageSound.lean tests/ssa/krishnaswami/AtomicErasure.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done
lib=.lake/build/lib/lean
mkdir -p "$lib/$d"
lake env lean -DautoImplicit=false -DwarningAsError=true -o "$lib/$d/Client.olean" "$d/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$d/Audit.lean"
lake env leanchecker --fresh "$k"
lake env leanchecker --fresh 'tests.ssa.«krishnaswami-lift-ra».Client'
python3 tests/ssa/krishnaswami/check_current.py --indices
node tests/ssa/krishnaswami/check_docs.cjs
```

With both author revisions in a local Git store, run
`python3 "$d/check_pin.py" "$SSA_V2"`. The optional check reads only the
ten modules in the inventory. See the [coverage guide][current] for
the larger SSA development.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[all]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/Thms.lean
[typed]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/Typed/Thms.lean
[seg]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/SafetyInst/Thms.lean
[runs]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/SafetyInstRuns/Thms.lean
[order]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/SafetyInstOrder/Thms.lean
[adequacy]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/Adequacy/Thms.lean
[erase]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/EraseTyped/Thms.lean
[relabel]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/Atomic/RelabelRuns/Thms.lean
[stage]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/Atomic/StageSound/Thms.lean
[stage-er]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/Atomic/StageEraseRun/Thms.lean
[example]: ../../../Silmaril/SSA/KrishnaswamiLift/RA/Atomic/StageExample/Thms.lean
[proof]: ../../../Silmaril/Proofs/SSA/KrishnaswamiLift/RA/Atomic/StageExample.lean
[triples]: ../../../Silmaril/SSA/KrishnaswamiRuns/RA/RelabelPool/Defs.lean
[over]: ../../../Silmaril/SSA/Krishnaswami9BA/RA/PoolAdequacy/Defs.lean
[out]: ../../../Silmaril/SSA/KrishnaswamiDec16/RA/Sched/Defs.lean
[ctx]: ../../../Silmaril/SSA/KrishnaswamiDec16/RA/PoolAdequacy/Defs.lean
[names]: ../../../tests/ssa/krishnaswami-lift-ra/names.tsv
[files]: ../../../tests/ssa/krishnaswami-lift-ra/source.tsv
[client]: ../../../tests/ssa/krishnaswami-lift-ra/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-lift-ra/Audit.lean
[pin]: ../../../tests/ssa/krishnaswami-lift-ra/check_pin.py
[step2]: krishnaswami-step2.md
[partial]: comparisons/krishnaswami-partial-ro.md
[algebras]: ../../../tests/ssa/krishnaswami/Step2.lean
[translate]: ../../../Silmaril/SSA/KrishnaswamiPartialRo/Conc/SafetySound/Thms.lean
[closed]: ../../../Silmaril/SSA/KrishnaswamiPartialRo/RA/AdequacyRuns/Thms.lean
[old]: krishnaswami-atomic-erasure.md
[current]: current.md
