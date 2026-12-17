# Release–acquire soundness at Decision 76

[**Neel Krishnaswami**][notice] chose hereditary total validity (T⇓)
as the default in *ssa-v2* at `1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172`.
For release–acquire (RA), a total typing tests the **sequentially
consistent (SC) hereditary lower closure at the erased part**, for
every level ceiling and lockset allowed by the observation. To
conclude that the native RA scheduler terminates, use a separate
adequacy theorem.

Import [`Silmaril.SSA.KrishnaswamiTotalMode.RA.Thms`][api] and qualify
the names with **`SSA.TotalMode`**. This selects the author's new default
for SC and RA together. All earlier imports, including their original
plain names, retain their meaning. The shared judgement type still has
historical field notation. Write `TotalMode.Ref.CJudg.Sem E j` explicitly
when you want the modern SC conclusion.

A later release adds [guarded total validity and native RA adequacy](krishnaswami-started-ra.md).

## Which theorem should I use?

| Goal | Name under `SSA.TotalMode` | What the total typing uses |
| --- | --- | --- |
| Joint interpretation under a chosen pair of equalities | `Ref.CDerOn.sound_ra` | `scTotCl` through erasure |
| Standard heap and SC pool equality | `RAV.sound_ra_std` | The same hereditary reading |
| Previous joint or standard interpretation | `Ref.CDerOn.sound_ra_lvl`, `RAV.sound_ra_std_lvl`, `RAV.sound_ra_std_ofLaws_lvl` | `scTot` through erasure |
| Author's closed total triples on the RA machine | `Ref.CDerOn.run_tripleTotal_ra`, `RAV.run_tripleTotal_std` | Level-indexed soundness and threadwise adequacy |

The generic result takes an `RAV.Over` model, valid operation
specifications and action effects, and nonblocking SC base actions
(`step a w ≠ some ∅`). For **each flag** supply the following only
when the indicated rule is enabled.

| Rule | Obligation for `E b` |
| --- | --- |
| `law` | `SatOrderIn` with total premises read in `scTotCl T` |
| `eqEffectReg` or `eqEffectLab` | `InOrder` at the flag of the equation premise |
| `det` | `DetSoundOrderIn` with total premises read in `scTotCl T` |
| `fixUnif`, `fixUnifN` | `Unif`, `UnifN` respectively |

Both `sound_ra_std` and `sound_ra_std_lvl` require just the derivation
and `∀ b, Rl b .fixUnif → (poolEqRuns A).Unif`. The overview in
`SafetyRunsErase` still mentions two hypotheses. Its Lean signature
at this pin takes only `hU`. The rule `roInv` is partial. No additional
local-termination, determinism or read-only hypothesis is required.

## Read an RA judgement in SC

```lean
module
import Silmaril.SSA.KrishnaswamiTotalMode.RA.Thms

namespace SSA
open TotalMode.SC.Std (thr specs eff ax poolEqRuns)

theorem readStandard {Rl : Bool → SSA.Ref.CRuleD16 → Prop}
    (hU : ∀ b, Rl b .fixUnif → (poolEqRuns ℕ).Unif)
    {j : TotalMode.Ref.CJudg (thr ℕ) (eff ℕ)}
    (h : TotalMode.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) Rl j) :
    TotalMode.Ref.CJudg.Sem (fun _ => poolEqRuns ℕ) j :=
  (TotalMode.Ref.CJudg.semIn_raRunsTotCl (RAV.overT ℕ) Designated.SC.Std.specs_valid).1
    (TotalMode.RAV.sound_ra_std hU h)
end SSA
```

In the [definitions][defs], `Ref.raTotCl` keeps the RA knowledge test
on a view and owned part. It checks T⇓ on the erased part. The section
`raSectTotCl` lifts every SC part at the same bound on known names.
Thus `raTotCl_validAt_iff`, `raTotCl_validReg_sc` and
`raTotCl_validLab_sc` go both ways, including at every incoming label
value. The partial branch of `raRunsTotClSafety` is `raRunsSafetyPart`.

The [judgement proofs][proofs] distinguish both modes and both equation
forms. `raRunsTotClSafety_safeIn_iff` compares safety. The separate
`CJudg.semIn_raRunsTotCl` retains the effect of a typing and the chosen
equality at the equation's flag. `raRunsTotClSafety_toRunsPart` and
`raTotCl_safeT` transport premises of the induction. The previous
`raRunsSafety_safeIn_iff` and `CJudg.semIn_raRuns` still compare with
`SafeLvl` and `SemLvl`.

## A separate proof about the native machine

Krishnaswami explicitly leaves native total adequacy from T⇓ open in
`notes/concurrent/invariant-safety.md` §7.12, “The switch of the total
mode”, and `notes/concurrent/ra/README.md`. His total end theorems
above retain their statements, including `[Nonempty T.Fml]` in the
generic theorem.

The independent [Silmaril proof][native] applies to **non-atomic RA**.
The [client][client] imports it separately. Its `closedNative` takes
the safety component of `TotalMode.RAV.sound_ra_std`. At the same
model the two definitions of `raTotCl` are definitionally equal.
Then it applies `SSA.NativeRATotal.closed_cl` with

* standard nonblocking, `Designated.SC.Std.not_blocked`,
* a closed total region returning `(obsA T [Y] ⊤ ∅).star Q`,
* admission of `((w, emp), Obs.obs ⊤ ∅)` at the empty environment
  for **every** heap `w` in the given precondition.

The native triple excludes faults, divergence and reachable deadlock
on every admitted framed start. The view must be current on the owned
part. The frame is idle. This gives neither an atomic RA theorem nor
an equivalence for arbitrary observers of histories.

`allocation` uses Krishnaswami's allocate/read/free equation at either
flag to transport the hereditary post of the constant exit 7.
`allocationNative` obtains the native total triple with that lifted
post. `allocationReturns` exhibits an exit from the canonical lift of
the empty heap. The example enables every rule except `fixUnif`.

## Source correspondence and checks

The [hash table][delta] records the four RA Lean files and the RA
note changed since `488dd80e56e92af0a1f7b2bed52e6e11b609dd8e`.
The intervening revisions `3d7b6499`, `fa292a36` and `cb95f52c`
do not change those files. The final `lean/SSA/RA.lean` adds an import.

| Author module under `SSA.RA` | Public presentation |
| --- | --- |
| `SafetyRunsTotCl` | 13 declarations in the RA headers. The standard result uses [SC soundness at Decision 76][sc]. Silmaril also obtains the generic result via the SC theorem and the interpretation equivalence, reusing the joint induction. |
| `SafetyRunsErase` | 14 exports from `V63e9a0d7` and `Vff77e904`. Three level renames forward to [the revised generic induction][induction] and [the standard results][effect]. |
| `AdequacyRuns` | 10 unchanged statements from `Vccc6d3b1`, `Va743ddf4` and `V48b69ab8`, including `run_triple_std_noUnif`. |

The [two-column name map][map] replaces the 16 exact source keys in
the preceding overlay before longest-prefix lookup. Keep the [SC map][scmap]
alongside it. The other 24 names use the earlier kernel declarations.
The [audit][audit] checks exports, unique owners, proof forwarding,
the independent composition and transitive axiom use.

Run from the repository root. The fresh replay of the client includes
the RA headers, their proofs and the independent native theorem.

```sh
set -eu
t=tests/ssa/ra-total-mode
out=$(mktemp -d)
make check CHECK_TARGETS="+Silmaril.SSA.KrishnaswamiTotalMode.RA.Thms +Silmaril.SSA.KrishnaswamiNoUnifEnds.Thms +Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms +Silmaril.SSA.NativeRATotal.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/NoUnifEnds.lean
lake env lean -DautoImplicit=false -DwarningAsError=true -R "$t" -o "$out/Client.olean" "$t/Client.lean"
LEAN_PATH="$out" lake env lean -DautoImplicit=false -DwarningAsError=true --run "$t/Audit.lean"
LEAN_PATH="$out" lake env leanchecker --fresh Client
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiTotalMode/RA/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiTotalMode/RA/Defs.lean
[proofs]: ../../../Silmaril/Proofs/SSA/KrishnaswamiTotalMode/RA/Judg.lean
[client]: ../../../tests/ssa/ra-total-mode/Client.lean
[audit]: ../../../tests/ssa/ra-total-mode/Audit.lean
[native]: comparisons/native-ra-total.md
[sc]: krishnaswami-total-mode-sc.md
[scmap]: ../../../tests/ssa/krishnaswami-total-mode-sc/names.tsv
[induction]: krishnaswami-sound-in.md
[effect]: krishnaswami-eq-effect.md
[map]: ra-total-mode-names.tsv
[delta]: delta-ra-total-mode.tsv
