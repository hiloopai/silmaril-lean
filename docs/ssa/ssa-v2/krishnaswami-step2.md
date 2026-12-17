# Whole-lock acquisition in the standard judgement

**Whole-share acquisition can now contribute a nonblocking effect to a
standard derivation.** Import [`Silmaril.SSA.KrishnaswamiStep2.Thms`][api]
and use `SSA.Vff77e904`. The syntax of acquisition is unchanged. The
typing rule `acquire1` requires the entire unheld share and checks the
continuation with the held lock, invariant resource and updated observation.
The result combines the generator's effect with the continuation's. It
promises nonblocking only if the continuation does too.

[**Neel Krishnaswami**][notice] made and proved this change in *ssa-v2*,
`ff77e9047eafd3ef8dc127ac841d28152639861d`, step 2 of decision 72(c).
See `notes/concurrent/invariant-safety.md` §§7.10, 7.12 and
`notes/lab-assertions-fork.md` §9. Silmaril supplies the versioned
headers, import adaptations, [typed clients][client] and comparison.
The [preceding release](krishnaswami-rename-run.md) and the
[step 1 name map](krishnaswami-switch.md) keep their meanings.

## Choose the algebra and the reading

| API relative to `SSA.Vff77e904` | Contract |
| --- | --- |
| [`Ref.CEffAlg.pred_acquire1`][alg] | A predicate of `acquire1 v` must hold of `Fx.nbOnly`. This upper limit does not require the algebra to promise anything. `NoAcquire1` says that it promises nothing at every context, predicate and argument. |
| [`SC.Std.eff`][std] | `acquire1 v` and `acquire1Any` both give `Fx.nbOnly`. Ordinary `acquire v` gives `Fx.none`. Neither read-only nor determinacy follows. |
| [`RAV.Atomic.aEff`][atomic] | Whole-share acquisition still gives `Fx.none`. The client proves `NoAcquire1` for every such stage. |
| [`SC.Std.CDerOn.sound_std`][sound] | Partial safety on runs, total safety thread by thread, effects on the run order, and pool equations on runs. Supply uniformity if `fixUnif` is enabled and the total invariant law if `roInv` is enabled. No acquire guard. |
| [`Ref.CDerOn.soundIn_seg`][seg] and [`soundIn_runsSeg`][mixed] | Both use segment effects. In addition to the other premises, require `∀ b, R b .acquire1 → 𝓔.NoAcquire1`. All-rules theorems require `𝓔.NoAcquire1` directly. For the standard algebra the condition is exactly `∀ b, ¬ R b .acquire1`. A separately typed context may need the guard for its own rules too. |
| [`Ref.CDerOn.run_triple_ra`][ra] and [`run_triple_ra_seg`][raseg] | Choose the run or segment hypotheses explicitly. The latter retains the acquire guard. A triple also requires the RA machine over the SC model and the closed precondition. |

The two induction cases [`CDerOn.soundIn`][joint] and
[`CDerOn.effR`][order] use Krishnaswami’s
[whole-share generator](krishnaswami-acquire-full.md). The segment cases
use the guard. This release does not prove that every unguarded segment
soundness statement is false.

In the [rules][rules], `NoEqEffectA1` excludes the two effect-transfer
rules and `acquire1`. `NoDetA1` also excludes `det` and `fixUnif`.
`NoDetRoA1` further excludes `roInv`. The derived rules
[`CDerOn.joinObs`, `forkObs` and `exit`][obs] require only the last
set to be included at flag `false`. The [allocation example][example]
uses narrower derivations and widens them by monotonicity where needed.
Its [pool equation on runs][equation] remains unconditional.

## Try it

```lean
module
import Silmaril.SSA.KrishnaswamiStep2.Thms

namespace SSA.Vff77e904
example {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx SSA.Std.sigD16} :
    (SC.Std.eff A).acquire1Any (Γ := Γ) = Fx.nbOnly := rfl

#check SC.Std.CDerOn.sound_std
#check Ref.CDerOn.soundIn_runsSeg
#check SC.Std.prog3_ctxEq
end SSA.Vff77e904
```

The [client][client] imports both switches. `Client.input` exhibits a
resource in the precondition at every environment. `wholeTyped`
derives acquire followed by a jump returning unit. `wholeSound` gets
partial run validity and the nonblocking effect from standard soundness.
`standardGuard` proves the equivalence in the table using a lock variable.
The rule selection in `wholeTyped` *allows* `acquire1`.

## Manuscript and Lean at this pin

Decision **74** restricts `roInv` to partial mode in
`notes/concurrent/syntax.md` §3.9. The Lean constructors still quantify
over the mode. The run theorem still asks for `hRoT`. Decision **75**
chooses the least inductive determinacy predicate (F), already
[`Pool.DetR`](krishnaswami-det-runs.md). Step 2 neither changes that
predicate nor extends the `false` equation flag of effect transfer to
both flags. It does not settle general uniformity.

## Source comparison

The [49-file inventory](delta-step2.tsv) maps each changed Lean
source to a public header and pins its bytes by SHA-256. The parent
is `4a624ed5280b4ac5e75b33e45f8e074778a19d78`. At `ff77e904` the
`lean/` tree is `742eca48983167eb622c706faad460f1d841912c` and the
`notes/` tree is `007648e105432d088cec7f0bdf91dfa9a93eb560`.

The algebra is a parameter of the judgement. Changing a field requires
new instances of the judgement, derivations, meaning predicates and
their proofs. The [rules header][rules] reindexes the existing
constructors, checking their order against `SSA.Ref.CRuleD16`. Syntax,
resources, machines, run effects and the 112 concurrent rule tags are shared.
All 108 names from [step 1](switch-names.tsv) have the corresponding
spelling under `SSA.Vff77e904`.

The [comparison][audit] checks declaration kinds, universes, calling
conventions, types, recursor equations and implementation bodies.
It resolves historical spellings and record projections, expands
generated helpers, and checks the forwarding theorems separately.
It does not use proof irrelevance to compare bodies.

* In §7.12 Krishnaswami reports 205 changes in a dump of types and
  definition values. Comparing the two pins gives 190 changed types,
  10 changed types of generated helpers of `eff` and `aEff`, and
  5 changed definition values at unchanged types. There are also
  26 proof-only changes, 8 additions and one removal, `not_acquire1`.
* The comparison covers all 229 added or changed declarations outside
  the helpers. The helpers are compared in their parent expressions.
  The port has 1,331 matching signatures and 210 checked forwarders.
  Of the 814 declarations with bodies, 808 match as expressions.
* Six proofs from **unchanged** prerequisite files elaborate
  differently. The [reference builder][builder] compares their
  scripts with the individual spelling and tactic adaptations listed
  in `check_scripts`. The expression check permits no such exception
  in a changed file. Kernel replay includes all six.

## Reproduce

```sh
m=Silmaril.SSA.KrishnaswamiStep2.Thms
make check CHECK_TARGETS="+$m +Silmaril.SSA.KrishnaswamiSwitch.Thms \
  +Silmaril.SSA.RunEffects.Heap.Thms +Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen.Thms \
  +Silmaril.SSA.KrishnaswamiDetRuns.Compatibility.Thms +Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms"
for name in Step2 Switch AcquireFull; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "tests/ssa/krishnaswami/$name.lean"
done
lake env lean --run tests/ssa/krishnaswami/Step2Audit.lean
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 102 KrishnaswamiStep2
lake env leanchecker --fresh "$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

To compare with the author source, set `SSA_V2` to a local Git
checkout containing both pins and run
`lake env python3 tests/ssa/krishnaswami/check_step2.py "$SSA_V2"`.
The script builds both references in temporary directories using
Silmaril's toolchain. All 49 files compile verbatim. The script lists
the elaboration adjustments for ten unchanged dependencies of the
Lean 4.34 source.

[audit]: ../../../tests/ssa/krishnaswami/Step2Audit.lean
[builder]: ../../../tests/ssa/krishnaswami/check_step2.py
[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiStep2/Thms.lean
[alg]: ../../../Silmaril/SSA/KrishnaswamiStep2/Conc/EffAlg/Defs.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiStep2/Std/Eff/Defs.lean
[atomic]: ../../../Silmaril/SSA/KrishnaswamiStep2/RA/Atomic/StageEff/Thms.lean
[sound]: ../../../Silmaril/SSA/KrishnaswamiStep2/Std/DetConv/Thms.lean
[seg]: ../../../Silmaril/SSA/KrishnaswamiStep2/Conc/Sound/Thms.lean
[mixed]: ../../../Silmaril/SSA/KrishnaswamiStep2/Conc/SoundEqRuns/Thms.lean
[ra]: ../../../Silmaril/SSA/KrishnaswamiStep2/RA/AdequacyRuns/Thms.lean
[raseg]: ../../../Silmaril/SSA/KrishnaswamiStep2/RA/Adequacy/Thms.lean
[joint]: ../../../Silmaril/Proofs/SSA/KrishnaswamiStep2/Conc/SoundRunsOrder.lean
[order]: ../../../Silmaril/Proofs/SSA/KrishnaswamiStep2/Conc/SoundOrder.lean
[rules]: ../../../Silmaril/SSA/KrishnaswamiStep2/Conc/Rules/Defs.lean
[obs]: ../../../Silmaril/SSA/KrishnaswamiStep2/Conc/AssnLaws/Thms.lean
[example]: ../../../Silmaril/SSA/KrishnaswamiStep2/Std/EqExample/Thms.lean
[equation]: ../../../Silmaril/SSA/KrishnaswamiStep2/Std/EqPoolHolesRuns/Thms.lean
[client]: ../../../tests/ssa/krishnaswami/Step2.lean
