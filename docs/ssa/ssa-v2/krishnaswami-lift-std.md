# Neel Krishnaswami’s standard SC calculus at 2cf150ea

**Neel Krishnaswami** wrote *ssa-v2* and proved the results in
`lean/SSA/SC/Std/*.lean` at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`.
This port supplies 82 theorem signatures for his standard sequentially
consistent heap model. See the [notice and third-party credits][notice].
Silmaril added the versioned names, the proofs by conversion between
releases, the [client][client] and the [audit][audit]. Earlier imports
and the original `80df7eae` release keep their meanings.

## Using the results

Import [`Silmaril.SSA.KrishnaswamiLift.SC.Std.Thms`][api], or replace
`Std.Thms` with `Std.<source file stem>.Thms`. Take the names in the
last column relative to `SSA.V2cf150ea.SC.Std`. The [two-column map][map]
lists every source and kernel name. Apply its rows as exact overrides
when combining maps for different releases.

| Source files in `lean/SSA/SC/Std` | Purpose | Entry points |
| --- | --- | --- |
| `EffOrder`, `SoundOrder`, `SoundOrderEq` | Effects on runs, including the two proofs on their common domain | `CDerOn.effR_std`, `CDerOn.reg_effR_std`, `CDerOn.effR_eq_std`, `CDerOn.effR_agree_std` |
| `SoundRunsOrder` | Assemble the stated hypotheses for law satisfaction | `satOrder_std`, `satOrder_std_ofTrees` |
| `EqPoolRoCut`, `EqPoolRLaws`, `EqPoolHoles`, `EqPoolHolesR`, `EqPoolThr` | Equations in pools and safe pools with holes | `CEq.sound_std_inner`, `CEq.ctxEq_std_seg`, `CEq.ctxEqR_std_seg` |
| `Ctx`, `EqTEqEff`, `EqTEqCtx` | Syntactic congruence, semantic equality at a type, exits and scheduler outcomes | `CEq.cong_std`, `teqAt_plug_std`, `CEq.teqAt_ctx_std_inner` |
| `Le`, `LePool`, `LeTEq` | Choice, refinement and the two exits | `choiceRules_all`, `CLe.poolLeAt_std`, `CLe.poolLeAtS_std` |
| `MetaAx`, `MetaBeta`, `MetaComm`, `MetaRewrite` | Frame elimination, substitution, weakening, β, η and rewriting | `cDer_iff_noFrame`, `ssubst_eqReg`, `arr_beta`, `arr_eta`, `rewrite_typing_at` |
| `Example`, `ExampleLock`, `EqExample`, `UnitPred`, `UnitDeadlock` | Typed heap and lock programs, unit predicates and counterexamples | `prog1_der`, `prog2_der`, `exit7_der`, `CDerOn.out_ro_one_std`, `n3` |

## Which hypotheses matter?

All three routes to an effect on runs keep the author's rule set `R`.
The excluded eq-effect rules are `eqEffectReg` and `eqEffectLab` at
flag `false`. Exclusions of `acquire1` and `roInv` in this table
apply at both flags.

| Theorem on regions | Mode | Heap axioms | Excluded rules |
| --- | --- | --- | --- |
| `CDerOn.effR_std` | Partial | Arbitrary `Ax` | `acquire1`, eq-effect |
| `CDerOn.reg_effR_std` | Either | Arbitrary `Ax` | `roInv`, eq-effect |
| `CDerOn.reg_effR_eq_std` | Either | Standard `ax` | `acquire1`, `roInv` |

The last route allows eq-effect. The judgement theorem gives
`TySafeIn` and `Eff`. On the intersection with the first route,
`effR_agree_std` identifies the two proofs by proof irrelevance and
supplies the run effect. For an immediately joined fork,
`effR_forkJoin_of_der` uses **both** the fork typing and the sequential
typing. Its conclusion uses the effect of the latter.

For the segment soundness theorems, an equation at flag `false` uses
no thread laws. At flag `true`, `CEq.ctxEq_std_seg` and
`CEq.ctxEqR_std_seg` retain the implications from permission to use
`det` and `fixUnif` to the corresponding semantic laws. They also
exclude `acquire1`. Ordinary pool observations use
`SSA.Pool.Fill.CtxEqRev`. The `R` result uses `CtxEqR` and records
possible stuckness. See the [pool orders][orders]. Neither result
asserts full uniformity. The [soundness theorems on runs][partial]
have their own hypotheses.

A *typed term context* has a proof of `SSA.V2cf150ea.Ref.CCtxDer`.
`teqAt_plug_std` takes semantic equality at the hole. Its signature
changes indirectly through the side typings in the context. The
syntactic theorem `CEq.cong_std` derives a plugged equation when both
rule sets are `NoEqEffect`. The partial deadlock example `n3` has a
typing with no heap axioms and lacks both the `nb` and `ro` unit
predicates. A partial typing alone does not imply termination.

## Compatibility and checks

The [effect algebra][step2], judgement and law table from `ff77e904`
survive at this pin. The [definitions header][defs] exports the same
`eff`. Derivations use `SSA.V60339516.Ref.CDer` and `CDerOn`.
The read-only framing rule can conclude only a partial typing and
requires a lockset-free replacement. Conversion to the preceding
calculus preserves the judgement, the rule set and both flags.
The generic context conversion does the same for each side typing.

This suffices to reuse the earlier semantic proofs. For the four
`EqExample` typings, `NoDetRoA1` permits the reverse conversion
because it excludes `roInv`. For the heap, lock and deadlock programs
whose rule sets admit it, the port reconstructs Krishnaswami’s
derivations with the current constructors. The structural rules use
the current generic theorems. The port defines no new rule family.

The [client][client] exhibits an initial state and uses the equation
between the heap program and the constant exit at seven at both flags.
`changeEffect` applies `eqEffectReg` to the allocate-and-free program
using the two endpoint typings and the standard `allocFree` axiom.
`allocFreeEffect` interprets the resulting effect on runs.

Run from the repository root.

```sh
m=Silmaril.SSA.KrishnaswamiLift.SC.Std.Thms
e=Silmaril.SSA.KrishnaswamiPartialRo.Std.EqPoolHolesRuns.Thms
t=tests/ssa/krishnaswami-lift-std
make check CHECK_TARGETS="+$m +$e"
lake env lean -DwarningAsError=true -DautoImplicit=false "$t/Client.lean"
lake env lean -DwarningAsError=true -DautoImplicit=false --run "$t/Audit.lean"
lake env leanchecker --fresh "$m"
```

The audit checks exported theorem names, unique owners, private proof
imports and transitive axioms. Lean sometimes regenerates equation and
simp lemmas for historical definitions. The audit compares their types
and checks differing proofs in the kernel. It traverses the dependencies
of every copy. The map covers theorem statements only.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiLift/SC/Std/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiLift/SC/Std/Defs.lean
[client]: ../../../tests/ssa/krishnaswami-lift-std/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-lift-std/Audit.lean
[map]: ../../../tests/ssa/krishnaswami-lift-std/names.tsv
[orders]: krishnaswami-run-order.md
[partial]: comparisons/krishnaswami-partial-ro.md
[step2]: krishnaswami-step2.md
