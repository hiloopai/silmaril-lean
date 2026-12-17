# Read-only invariance for total release–acquire typings

[**Neel Krishnaswami**][notice] adds the total rule `roInvTot` to his
concurrent calculus in *ssa-v2*. Import
[`Silmaril.SSA.KrishnaswamiRoTot.RA.Thms`][api] for his release–acquire
(RA) results through `8f0221eb387cd6d8c28889dfcb8d7a257952d98c`.
For the extended rule set and its applications use **`SSA.V029ee33c`**.
For the one renamed theorem use **`SSA.V8d3c3398.RAV.run_triple_std_ofLaws_lvl`**.
The [preceding RA import][prev] retains its own calculus and hypotheses.

For the guarded and level triples alone, import
[`Silmaril.SSA.KrishnaswamiRoTot.RA.AdequacyRuns.Thms`][ends].
The same header exposes `Ref.raRuns_run_triple_ra`,
`Ref.raTotCl_run_tripleTotal_ra` and `RAV.validRuns_poolTripleTotalV`
in `SSA.V029ee33c`. These are exports of the earlier semantic
transfer theorems. Their hypotheses and kernel names are unchanged.

## What the rule preserves

In [the generic calculus][rules], start with a **total** typing of
region `r` at stoup `L`, precondition `P` and read-only effect `ε`.
The rule requires `L.LocksetFree`. For every environment `γ` and
exit value `e`, setting the lockset in the observation to any finite
set must preserve membership in `L.at γ e`. For any assertions
`F'`, `F` and suffix effect `δ`, the conclusion keeps `r` total with

* stoup `((L.and F').star F).seq (𝓔.fx δ)`,
* precondition `(P.and F').star F`,
* effect `𝓔.seq ε δ`.

The [RA clause][ro] `Ref.raTotCl_roInvTotAtR` uses guarded SC validity
through erasure in both directions. Its effect premise is `CEffRegR`
at a read-only effect. This step neither establishes full uniformity of
pool equality nor supplies the rule for the level reading of totality.

## Which rule sets are allowed?

Here `Rl` selects a rule at a Boolean flag. Typings use `false`.
Disabling a typing rule there leaves its permission at `true` unrestricted.
The table lists the read-only conditions. The other premises of each
theorem remain in force.

| Interpretation | Public entry points | Read-only conditions |
| --- | --- | --- |
| Guarded runs (T⇓) | `Ref.CDerOn.sound_ra`, `RAV.sound_ra_std`, plain closed triples | Both rules allowed. |
| Level validity | `Ref.CDerOn.sound_ra_lvl`, level closed triples, standard `_lvl` forms | `hRT : ¬ Rl false .roInvTot`. Partial `roInv` may be enabled. |
| Threadwise validity with effect order on runs | `sound_ra_byThread`, `rsafe_ty_byThread`, `sound_ra_std_byThread` | `Ref.CRule.NoRo Rl` excludes **both** `roInv` and `roInvTot` at `false`. |
| Segment effect semantics | `sound_ra_seg`, `sound_ra_runsSeg` and their standard forms | Both rules allowed. Each uses the corresponding threadwise clause. |
| Atomic stage typings | `RAV.Atomic.CDerOn` in [StageSound][atomic] and [StageEraseRun][erased] | `NoRo`, plus exclusion of both equation-effect rules at **both** flags. Either typing mode gives a **partial** triple. |

The [generic guarded triples][ends] take valid specifications and effects,
nonblocking SC base actions, and hypotheses on the chosen `E b` for
each enabled rule. Both `run_triple_ra` and `run_tripleTotal_ra`
read laws and determinism at guarded `scTotCl T` via `SatOrderIn`
and `DetSoundOrderIn`. Equation effects require `InOrder`. The
two uniformity rules require `Unif` and `UnifN` separately.
The [level triples][level] use `SatOrder` and `DetSoundOrder`.
Only the generic total **level** triple needs `[Nonempty T.Fml]`
among these four triples.

At the standard model the remaining rule hypothesis in the plain
soundness and end theorems is
`∀ b, Rl b .fixUnif → (poolEqRuns A).Unif`. The partial
`RAV.run_triple_std_noUnif` accepts `∀ b, ¬ Rl b .fixUnif`.
The closed triples still require entry at every heap in the
precondition. Total adequacy requires the full observation returned
alongside the residual post. These are the [non-atomic RA
conclusions][prev]. [Relabeling a standard program into the stage][relabel]
does not give totality for arbitrary atomic programs.

## Use the new rule

```lean
module
import Silmaril.SSA.KrishnaswamiRoTot.RA.AdequacyRuns.Thms

namespace SSA
open V029ee33c.Ref (CRule CDerOn)
open Vff77e904.SC.Std (eff)
open Designated.SC.Std (thr ax specs specs_valid poolEqRuns)

theorem withoutFullUniformity {j : Vff77e904.Ref.CJudg (thr ℕ) (eff ℕ)}
    (h : CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) (fun _ c => c ≠ .fixUnif) j) :
    j.SemIn (V029ee33c.Ref.raRunsTotClSafety (RAV.overT ℕ) specs_valid) fun _ => poolEqRuns ℕ :=
  V029ee33c.RAV.sound_ra_std (fun _ e => absurd rfl e) h
end SSA
```

The [independent client][client] starts with a lockset-free return
assertion for 7. It applies `roInvTot` with the observation as a
frame, then rearranges the post to put the observation first.
`enabled` checks that the rule set admits `roInvTot` and that the
lifted empty heap is an admitted input. `nativeSeven` applies the
guarded total theorem. `partialSeven` forgets the mode and applies
the partial theorem with full uniformity disabled. `atomicCAS` uses
the author's separate partial triple for an erased compare-and-swap.

## Source correspondence

See `notes/concurrent/invariant-safety.md` §7.12, “ro-inv↓ in CDer”,
and `notes/concurrent/ra/README.md`. Krishnaswami introduced the rule
at `029ee33c7f2a022ced9aab709519aa7b191b8c63` (Decision 78).
At `8d3c3398f1c98f48710238068c37b3059f4703a8` he renamed
`RAV.run_triple_std_ofLaws` to `RAV.run_triple_std_ofLaws_lvl`.
Its premises, including `hRT`, are unchanged. `8f0221eb` corrects
four references in `notes/concurrent/total-runs.md`. The RA Lean
tree is identical to that at `8d3c3398`.

The [source hashes][hash] cover the edited RA files and the note.
Apply the [62 exact name overrides][names] after the preceding
RA and new generic and SC maps. Drop the obsolete **source** key
`SSA.RAV.run_triple_std_ofLaws` at the final pin. Its intermediate
public spelling `SSA.V029ee33c.RAV.run_triple_std_ofLaws` remains
available. At `029ee33c` use that pair in place of the sole
`V8d3c3398` row.

| RA source modules | Entries | Coverage |
| --- | ---: | --- |
| `SafetyRunsTotCl`, `SafetyRunsErase`, `AdequacyRuns` | 15 | Read-only clause, soundness, closed triples and level names |
| `SafetyInst`, `SafetyInstRuns`, `SafetyInstOrder` | 8 | Segments and threadwise validity |
| `Adequacy`, `EraseTyped`, `Atomic.RelabelRuns` | 25 | Closed, contextual, erased and relabeled results with updated derivation premises |
| `Atomic.StageSound`, `Atomic.StageEraseRun`, `Atomic.StageExample` | 14 | Restricted stage results, CAS derivation, run proofs and return corollaries |

Of these entries, two are new at `029ee33c`, 19 have syntactically
changed types, and 37 more use the enlarged rule system through the
same printed types. The two closed CAS statements keep their types.
Their proofs now apply the updated guards. Both return corollaries
use those proofs. Silmaril uses the
[independent comparison of rule sets][compare] to reuse the level
proofs and the earlier CAS typing. The rule, soundness statements
and CAS example are Krishnaswami's.

## Reproduce the checks

The [audit][audit] checks names, visibility, unique declaration
owners, proof forwards, guard and adequacy dependencies, and transitive
axioms. Run from the repository root.

```sh
set -eu
t=tests/ssa/ro-tot-ra
a=tests/ssa/started-ra
out=$(mktemp -d)
make check CHECK_TARGETS="+Silmaril.SSA.KrishnaswamiRoTot.RA.Thms +Silmaril.SSA.KrishnaswamiStartedTotal.Compatibility.Thms +Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms +Silmaril.SSA.NativeRATotal.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true "$a/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$t" -o "$out/Client.olean" "$t/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$a" -o "$out/RAOwners.olean" "$a/RAOwners.lean"
LEAN_PATH="$out" lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean"
LEAN_PATH="$out" lake env leanchecker --fresh Client
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/Thms.lean
[prev]: krishnaswami-started-ra.md
[rules]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/Rules/Defs.lean
[ro]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/ReadOnly/Thms.lean
[atomic]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/Atomic/StageSound/Thms.lean
[erased]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/Atomic/StageEraseRun/Thms.lean
[ends]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/AdequacyRuns/Thms.lean
[level]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/LevelEnds/Thms.lean
[relabel]: ../../../Silmaril/SSA/KrishnaswamiRoTot/RA/Atomic/RelabelRuns/Thms.lean
[client]: ../../../tests/ssa/ro-tot-ra/Client.lean
[hash]: delta-ro-tot-ra.tsv
[names]: ro-tot-ra-names.tsv
[compare]: ../../../Silmaril/SSA/KrishnaswamiRoTot/Generic/Calculus/Conc/Comparison/Thms.lean
[audit]: ../../../tests/ssa/ro-tot-ra/Audit.lean
