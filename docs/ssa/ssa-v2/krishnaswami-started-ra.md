# From guarded total validity to a native RA triple

[**Neel Krishnaswami**][notice] proves total adequacy for the non-atomic
release–acquire (RA) machine in *ssa-v2* at
`933cfb5aff9ca6264a259df42209cfcd84a2c1f3`. Import
[`Silmaril.SSA.KrishnaswamiStartedRA.Thms`][api] and qualify the
theorems with **`SSA.V933cfb5a`**. The [earlier Decision 76 import][old]
keeps its original interpretation and end theorems.

A later release adds [RA soundness for the total read-only rule](krishnaswami-ro-tot-ra.md).

## Which premises do I need?

| Input | Theorem under `SSA.V933cfb5a` | Additional premises |
| --- | --- | --- |
| SC run validity and an SC scheduler total triple | `RAV.validRuns_poolTripleTotalV` | Run validity at **every** heap in the scheduler precondition, with a name bound covering its support, the desired return post and empty spawn post. The scheduler post may differ. |
| Guarded SC or RA validity for a closed region | `Ref.scTotCl_run_tripleTotal_ra` or `Ref.raTotCl_run_tripleTotal_ra` | Nonblocking base actions, the full observation returned, and entry at every admitted heap. |
| Closed total derivation, chosen equations and effects | `Ref.CDerOn.run_tripleTotal_ra` | The preceding conditions, valid specifications and effects, and the hypotheses of `Ref.CDerOn.sound_ra` below. |
| Closed total derivation in the standard heap model | `RAV.run_tripleTotal_std` | The returned observation, entry, and full uniformity at each flag enabling `fixUnif`. |

Here SC means sequential consistency. Entry requires
`((h, emp), Obs.obs ⊤ ∅) ∈ P.sat .unit` for **each** `h ∈ Pre`.
The exit type has assertion `(obsA T [A] ⊤ ∅).star Q`. At an RA
start `R.upPre Pre` requires that the owned part erase into `Pre`
and the view be current there. The memory also contains an idle frame.

In the [pool proof][pool], run validity excludes faults and supplies
the precise framed return post. The SC scheduler triple rules out
divergence and reachable deadlock by erasure. The [closed-region
proof][closed] uses `Ref.scTotCl_validRuns_exit` to recover `exitPostT Q`
with no observation left in the residual part. The native post uses
`RAV.plusR` and `R.upQ`. Each exit has a representative fresh for
any given finite set, with the frame preserved and the view advanced
or unchanged. These theorems concern an `RAV.Over` machine.

## The guard and the level reading

The RA Lean files are identical at `1fa142a6` and
`25ea548207a0332595ca5f20451eb4aef9db2073`. The [SC dependency][guard]
changed. An ordinal stage of T⇓ always requires run validity.
It requires a step or prefix replacement at a smaller stage **if a
fitting start exists**. `Ref.raTotCl` uses this relation on the erased
part. The RA knowledge test still sees the view and the owned part.
`raTotCl_validReg_sc` and `raTotCl_validLab_sc` reflect as well as
preserve validity. The partial branch uses SC runs.

The generic [soundness proof][sound] instantiates the joint induction.
For each flag, enabled laws require `SatOrderIn`, and enabled
determinism requires `DetSoundOrderIn`, both at the guarded SC
relation. Equation effects require `InOrder`. Full and name uniformity
are separate obligations for `fixUnif` and `fixUnifN` respectively.
The [standard theorem][std] gets these premises from [SC soundness][sc] except for
full uniformity where enabled.

The [generic level endpoint][generic] `Ref.CDerOn.run_tripleTotal_ra_lvl`
keeps the earlier law and determinism premises and `[Nonempty T.Fml]`.
The new plain theorem needs no such instance. At this pin the
two standard total endpoints have the same type. The plain one
uses T⇓. The partial endpoint `Ref.CDerOn.run_triple_ra` still
uses the earlier hypotheses. No equivalence of the two sets of
generic premises is asserted.

## Public client

```lean
module
import Silmaril.SSA.KrishnaswamiStartedRA.Thms

namespace SSA
open V933cfb5a.SC.Std (poolEqRuns specs eff thr ax)
open Designated.SC.Std (specs_valid)

theorem guardedRA {rules : Bool → Ref.CRuleD16 → Prop}
    (hU : ∀ b, rules b .fixUnif → (poolEqRuns ℕ).Unif)
    {j : V933cfb5a.Ref.CJudg (thr ℕ) (eff ℕ)}
    (h : V933cfb5a.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) rules j) :
    j.SemIn (V933cfb5a.Ref.raRunsTotClSafety (RAV.overT ℕ) specs_valid) fun _ => poolEqRuns ℕ :=
  V933cfb5a.RAV.sound_ra_std hU h
end SSA
```

The [independent client][client] migrates an earlier region proof in
one direction. It applies both standard total endpoints to the constant
exit 7. For Krishnaswami's allocate/read/free program it transports
the post along the pool equation at either flag, applies his guarded
adequacy theorem and exhibits an exit from the canonical empty heap.
Only that last existence step uses `NativeRATotal.exists_exit`.
Silmaril's [independent earlier transfer][native] is separate from the
author's proof and absent from the public RA import.

## Source correspondence and reproduction

See Krishnaswami's `notes/concurrent/ra/README.md`, “The total end
theorem from (T⇓)”. The [hash table][hash] covers the RA delta.
The [name map][map] overrides 21 exact keys after the earlier RA
and guarded SC maps. Thirteen are in `SafetyRunsTotCl`. Of the
remaining eight in `PoolAdequacy` and `AdequacyRuns`, six names
are new, one generic type changes, and one standard proof changes.

Run from the repository root. The [audit][audit] checks the signatures
and bodies of the proof forwards, proof paths, unique owners, public
visibility and all transitive axioms of the component and client.

```sh
set -eu
t=tests/ssa/started-ra
out=$(mktemp -d)
make check CHECK_TARGETS="+Silmaril.SSA.KrishnaswamiStartedRA.Thms +Silmaril.SSA.KrishnaswamiStartedTotal.Compatibility.Thms +Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms +Silmaril.SSA.NativeRATotal.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/ra-total-mode/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$t" -o "$out/Client.olean" "$t/Client.lean"
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$t" -o "$out/RAOwners.olean" "$t/RAOwners.lean"
LEAN_PATH="$out" lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean"
LEAN_PATH="$out" lake env leanchecker --fresh Client
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiStartedRA/Thms.lean
[old]: krishnaswami-ra-total-mode.md
[guard]: krishnaswami-started-total.md
[pool]: ../../../Silmaril/Proofs/SSA/KrishnaswamiStartedRA/PoolAdequacy.lean
[closed]: ../../../Silmaril/SSA/KrishnaswamiStartedRA/Closed/Thms.lean
[sound]: ../../../Silmaril/Proofs/SSA/KrishnaswamiStartedRA/Sound.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiStartedRA/SafetyRunsTotCl/Thms.lean
[generic]: ../../../Silmaril/SSA/KrishnaswamiStartedRA/GenericEnd/Thms.lean
[client]: ../../../tests/ssa/started-ra/Client.lean
[native]: comparisons/native-ra-total.md
[hash]: delta-started-ra.tsv
[map]: started-ra-names.tsv
[audit]: ../../../tests/ssa/started-ra/Audit.lean
[sc]: krishnaswami-started-sc.md
