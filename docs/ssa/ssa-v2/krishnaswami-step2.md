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
