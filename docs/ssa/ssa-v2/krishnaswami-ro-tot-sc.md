# Total read-only typing on SC runs

[**Neel Krishnaswami**](../../../NOTICES/KrishnaswamiSSA/README.md)
authored the SSA-v2 calculus, sequentially consistent (SC) semantics, soundness
proofs and example programs. With the total read-only rule, an invariant can
remember the exact set of outstanding lock obligations. The **original exits**
must ignore changes to that set. The [generic rules](krishnaswami-ro-tot-generic.md)
explain the dual restriction on the invariant in partial mode.

## Use the rule and observe the program

[The Lean client](../../../tests/ssa/ro-tot-sc/Client.lean)
is an independent application. It starts with a total jump returning 7 and a
pure assertion of that value. `boundary` checks that the empty-lockset token
fails the partial rule's independence test. `returned` applies `.roInvTot`
to carry this token. `scheduled` uses Krishnaswami's equation to transfer the
resulting total contract from the jump to `prog3`, which allocates a cell,
reads it and frees it. The allocating program itself need not be read-only.

From the empty owned heap beside **any** heap frame, the scheduler cannot
fault, diverge or block. `seven` proves existence of a return and that every
return is 7, accounting for renaming of fresh names. The heap guarantee in
`scheduled` uses the author's framed triple with `Machine.plus`, which allows
extra resources. `contextual` proves equality of extended scheduler observations
in run-valid closing tests at either equation flag. These tests have an empty
initial token store, a join with the frame and a known set supporting both heaps.

```lean
module

import Silmaril.SSA.KrishnaswamiRoTot.SC.Thms

open SSA

#check V029ee33c.Ref.CDerOn.roInvTot
#check V029ee33c.SC.Std.CDerOn.run_tripleTotal_below_std_noUnif
#check V8d3c3398.Ref.CDerOn.ctxEq
#check V8d3c3398.Ref.CDerOn.ctxEq_lvl
```

## Choose a soundness theorem

In the table, module suffixes follow `Silmaril.SSA.KrishnaswamiRoTot.SC.`
and end in `.Thms`. The first revision uses `SSA.V029ee33c.Ref` for the
general calculus and `SSA.V029ee33c.SC.Std` for the standard model.
The same `Ref.CDerOn` is the judgement at both revisions.

| Module | Entry point | Premises and conclusion |
| --- | --- | --- |
| `Conc.SoundRunsOrder` | `CDerOn.soundIn` | For a moded safety relation, supply each enabled read-only clause at flag `false`, the partial interpretation and the applicable law, order, determinism and uniformity obligations. |
| `Conc.TotClSound` | `scTotCl_roInvTotAtR` | Proves `SafeRel.RoInvTotAtR` for guarded hereditary safety from equivariance, no invention, W1 and locality. Uses run validity in that total interpretation, a read-only run effect and lockset-free exits. No all-starts premise. |
| `Conc.TotClSound` | `CDerOn.sem_pool` | For pool equality, require the four machine conditions above, valid primitive specifications and effects, nonblocking base actions, hereditary laws and full uniformity where enabled. Derives order inclusion, determinism and restricted uniformity. |
| `Std.TotCl` | `CDerOn.sound_std`, `regT_std`, `totCl_std_lab` | The standard interpretation supplies the laws. Full uniformity remains a premise when `fixUnif` is enabled. `regT_std` gives total safety and the run effect. |
| `Std.ClosedBelow` | `CDerOn.run_tripleTotal_below_std_noUnif` | Disable `fixUnif` at both flags. Supply an equation, a total typing of its right side with the discharged exit token, and the entry assertion on the chosen initial heaps. Obtain a scheduled total triple for the left side. |
| `Conc.EqPoolHolesT3` | `CDerOn.ctxEq_inner`, `CDerOn.ctxEq_thrS`, `CEq.ctxEq_inner`, `CEq.ctxEq_thrS` | Segment-based closing tests (`Pool.Fill.CtxEqRev`). The true-flag forms retain law, determinism and uniformity premises. |
| `Conc.EraseLayers` | `SSA.V029ee33c.SC.CtxEqAt` | Quantifies over syntactically derivable contexts `SSA.V029ee33c.Ref.CCtxDer`. Compares ordinary `out` and excludes faults on both sides. |

### Names changed at 8d3c3398

Use `SSA.V8d3c3398.Ref.CDerOn.reg_valid`, `lab_valid`, `eqReg_pool`
(`Conc.TotClSound`) and `ctxEq` (`Conc.EqPoolHolesRuns`). These four
corollaries have the premises of `sem_pool`. They need neither a separate
determinism proof nor exclusion of the total rule. `ctxEq` concludes
`SSA.V4b3f8f5b.SC.Pool.Fill.CtxEqRuns`, covering return, divergence and
deadlock via `outPlus`.

The four original level-based statements retain their old addresses and
gain `_lvl` aliases under `SSA.V8d3c3398.Ref.CDerOn`. Nine standard
statements likewise gain `_lvl` under `SSA.V8d3c3398.SC.Std`. Unchanged
declarations keep their first address. The [name map](../../../tests/ssa/ro-tot-sc/names.tsv)
gives exact leaf imports and owners. In particular, the context judgement and
the four results in `EqPoolHolesT3` keep the first revision's namespace.

## Interpretation and provenance

The [guard at every stage](krishnaswami-started-total.md) and
[SC soundness with this guard](krishnaswami-started-sc.md) precede this port.
Krishnaswami's notes describe the amendment to decision 76 as an
interpretation. Decision 78 adds the total rule. Level totality and the
pointwise lower closure still require `¬ R false .roInvTot` in
`sound_std_lvl` and `sound_std_totBelow`. Where neither read-only rule
is supported, `CRule.NoRo R` excludes both at `false`. Full `Unif`
is not proved here. The later notes record a separate hereditary
release/acquire end theorem. This SC port makes no new RA claim.

| SSA-v2 revision | Source correspondence |
| --- | --- |
| `029ee33c7f2a022ced9aab709519aa7b191b8c63` | `lean/SSA/SC/{Conc,Std}`, two read-only clauses and dependent derivations. 255 mapped declarations. |
| `8d3c3398f1c98f48710238068c37b3059f4703a8` | 13 level names and four hereditary corollaries. 259 declarations in this reading. |
| `8f0221eb387cd6d8c28889dfcb8d7a257952d98c` | Same Lean tree. See `notes/concurrent/syntax.md` §3.9, `invariant-safety.md` §7.12, especially lines 2861–2920, and `total-runs.md` §§10.3–10.5, 10.8. |

The [source inventory](../../../tests/ssa/ro-tot-sc/source.tsv) hashes 23
changed SC files, 34 dependent files and the cited notes. The port preserves
both revisions. Silmaril adds versioned names, separate proof modules, the
client and the checks below.

## Reproduce

Run these commands from the repository root with the pinned toolchain and dependencies installed.

```sh
T=tests/ssa/ro-tot-sc
Q=Silmaril.SSA.KrishnaswamiRoTot.SC.Thms
make check CHECK_TARGETS="+$Q +Silmaril.SSA.TypedHoare.Completion.Thms"
out=$(mktemp -d)
lake env lean -DautoImplicit=false -DwarningAsError=true --root="$T" -o "$out/Client.olean" "$T/Client.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true --run "$2/Audit.lean" Client && leanchecker --fresh Client' _ "$out" "$T"
lake env leanchecker --fresh "$Q"
python3 -B "$T/check.py"
```

The audit checks visibility, forwarding, unique owners of every new constant
and transitive axioms. It reports repeated, identically typed generated
theorems in historical imports separately. The Python check uses fingerprints
of compiled interfaces, definition bodies and implementation scripts.

For a direct comparison, build `lake build +SSA.SC` and run
`lake env leanchecker --fresh SSA.SC` in each source revision's `lean/`
directory with Lean 4.34.0. Then run the following here. Use a local Git
repository containing the pins and absolute paths to the two built directories.

```sh
python3 -B tests/ssa/ro-tot-sc/check.py --authors "$SSA_REPO" "$EARLY_LEAN" "$LATE_LEAN" --author-bin "$LEAN_434_BIN"
```

This checks the source chain and imports, then follows dependencies in types
and proof bodies, including generated helpers. All 43 context interfaces,
including the nine reached from `CtxEqAt`, and two further proof dependents
are covered. The comparison preserves binder kinds, parameter names and
universe parameters. It translates historical names and the toolchains'
finite-set union instances. [Proof script comparison](../../../tests/ssa/ro-tot-sc/scripts.py)
accounts for explicit field applications, local macros, rewrites and the
revised aliases. It does not assert identity of elaborated proof terms across
toolchains.
