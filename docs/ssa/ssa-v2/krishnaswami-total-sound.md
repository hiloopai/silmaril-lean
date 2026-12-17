# Hereditary total soundness for SC

[**Neel Krishnaswami**][notice] proves a joint soundness theorem for
sequential consistency in *SSA-v2*, revision
`aa55df56b101537cecd84b3411535fad12ca07fb`. In the induction, partial
typing uses validity on runs and total typing uses the hereditary
relation (T⇓). **Standard soundness assumes `TotClLocalEnds` and
uniformity for every flag at which `fixUnif` is enabled.** The standard
determinism rule itself needs neither premise. Krishnaswami later
[discharges the local triple premise at fitting starts](krishnaswami-local-ends.md).

Use [`Silmaril.SSA.KrishnaswamiTotalSound.Thms`][api] or the
[definitions][defs]. The [name map][map] inserts `Vaa55df56` after
`SSA` for the changed declarations. Names in the table are relative
to `SSA.Vaa55df56`. Each row abbreviates repeated namespace prefixes. Original definitions and earlier statements
remain available under their previous names.

## From a fitting start to soundness

Each source path below is relative to `lean/SSA/SC/`. The links open
the corresponding public Lean headers.

| Source | API | Role |
| --- | --- | --- |
| [Thread/DetThruOrder.lean][order] | `SC.Pool.DetThru.conv` | Reverse `LeRet` given deterministic replay, nonblocking and nondivergence of the right tree at fitting starts. |
| [Thread/DetThruAll.lean][all] | `SC.Pool.detConvStart`, `DetConvStart.detConv`, `detConv` | Derive replay and nonblocking from `DetR`. Recover the [historical converse][old]. |
| [Thread/PoolLawGoals.lean][goals] | `Ref.CTotEnds`, `SC.CValidRegT.totEnds`, `Ref.forkFirst_ends`, `Ref.forkPast_ends` | Extract total triples on the child or retained parent part. The two `_totT` forms specialize to original total validity. |
| [Conc/EqPoolRunsFork.lean][fork] | `Ref.poolLawRuns_forkFirst_ends`, `Ref.poolLawRuns_forkPast_ends` | Obtain the fork equations for local computations with pointwise triples. The original premises suffice by `totEnds`. |
| [Conc/EqPoolRunsLaw.lean][law] | `Ref.PoolTotLaws`, `poolEqAtRuns_ofLawsIn`, `poolEqAtRuns_ofLaws`, `satOrderIn_ofPool` | Isolate discard and the two fork laws at an arbitrary total relation. Dispatch the other cases to the existing pool laws. |
| [Conc/TotClSound.lean][sound] | `Ref.CDerOn.soundIn_totCl`, `SC.EqSemRuns.pool_detSoundOrderIn_totCl`, `Ref.satOrderIn_totCl_ofPool` | Instantiate the joint induction, determinism and the laws at (T⇓). |
| [Std/TotCl.lean][std] | `SC.Std.detSoundOrderIn_totCl_std`, `satOrderIn_totCl_std`, `CDerOn.sound_std_totCl`, `CDerOn.regT_std_totCl` | Specialize to standard pool equality at both flags. Region soundness returns hereditary validity **and** the effect on the order. |

The machine hypotheses of `detConvStart` are (W1), equivariance,
no invention of names, local actions, no action returning `some ∅`
and equivariance of formula interpretation. Its nondivergence premise
quantifies over environments with a permutation action on states,
extensions of the name reservation, `Start` and `Fits`.
`TotCl.not_divAt` applies there because the region's empty stop
postcondition admits every stop token. A divergence at the initial
configuration would witness `DivAt` by reflexive reachability.

## Where the premises enter

- `Ref.scRunsTotClSafety_toRunsPart` lets the [generic induction][induction]
  use validity on runs for partial typings and both sides of equations.
  `soundIn_totCl` also requires valid specifications and action effects,
  the machine hypotheses, and the enabled law, order inclusion,
  determinism and uniformity obligations for the chosen equality.
- `Ref.poolTotLaws_totCl` obtains discard from `TotCl.ends_of_ro`
  and the read-only tree law at a part with a start. At a part without
  a start both directions of the comparison hold.
- `Ref.TotClLocalEnds T` asks that every **local** region valid in
  `SSA.Ref.scTotCl T` have `CTotEnds`. For each environment, satisfying
  part and sufficient name bound this gives an original total triple
  with existential level function, return and stop posts, ceiling and
  lockset. Fork-first uses purity and entailment. Fork-past uses
  precision, derived from validity when a start exists. The hereditary
  order clause can put a local tree below one with threads. This
  revision leaves the pointwise triple premise open.
- Standard pool equality supplies order inclusion and nominal
  `fixUnifN`. Arbitrary-map `fixUnif` still requires
  `∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif`.

The header also imports the [earlier standard results][inclusion]
`SSA.Va743ddf4.SC.Std.CDerOn.totCl_std` and `totCl_std_lab`.
These use original total soundness followed by inclusion in (T⇓).
The client `regionByInclusion` combines this route with the original
effect conclusion and only assumes enabled uniformity. It applies
to a **derivation**. It gives no original triple from hereditary
validity alone for an arbitrary local region, as `TotClLocalEnds`
would require.

This revision leaves `CJudg.Sem`
and the rule set unchanged. The change to `Conc/TotClSafety.lean`
is commentary only. See Krishnaswami's `notes/concurrent/total-runs.md`
§10.7 (P6), `invariant-safety.md` §7.12 and `theorems.md` §6.3
at this pin. The revised induction signature in `refinement.md`
requires order inclusion for effect transfer at either enabled flag.
It reads `roInv` only at partial mode. The new import in `lean/SSA/SC.lean`
is available through this topic’s public header.

## Run the clients

The [Silmaril examples][client] include `reverseAtStart`,
`soundWithSelectedLaws` and `soundRestricted`. The last disables
`.law` and `.fixUnif` at both flags. `closedTriple` takes both
standard premises and the initial heap assertion, and applies the
closed-program end theorem to the region's validity. `unitReturn` gives
a concrete derivation using the restricted rules and proves the total
triple of a closed unit return from **every** heap over natural-number
addresses.

```sh
make check CHECK_TARGETS="+Silmaril.SSA.KrishnaswamiTotalSound.Thms +Silmaril.SSA.KrishnaswamiHereditaryEnd.Std.TotClEnd.Thms"
t=tests/ssa/krishnaswami
out=$(mktemp -d)
lake env lean --root="$t" -DautoImplicit=false -DwarningAsError=true -o "$out/TotalSound.olean" "$t/TotalSound.lean"
lake env lean --run "$t/TotalSoundAudit.lean"
lake env lean --run "$t/ClosureAudit.lean" 7 KrishnaswamiTotalSound
lake env bash -c 'LEAN_PATH="$1:$LEAN_PATH" leanchecker --fresh TotalSound' _ "$out"
```

Relative to parent `eae673427254f2f9d243d12bc1c63dbdc9057097`,
22 declarations are new, `DetThru.conv` changes its type and six
theorems replace their proofs. The [ownership check][audit] covers
these 29 overrides and the four generated names under `PoolTotLaws`,
and checks the main proof dependencies. Apply the tab-separated overrides after the maps through
`8360033b`, replacing existing keys. The longest matching name prefix
wins. This increment includes three predicate values and the shape of
one structure. For this scope the comparison from Lean 4.34.0 to
nightly-2026-11-05 matched all 33 types and three predicate values
structurally after name translation. Theorem bodies are checked by
kernel replay. The source Lean tree is
`1a62ff166a140d266b3a9adec333d90c24c56a7f` and the notes tree is
`4d367d9e46f3e2f60eb8ad25e3e33bfc2015a8a8`. Silmaril supplies
the versioned headers, import and name adaptations, clients and checks.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Defs.lean
[order]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Thread/DetThruOrder/Thms.lean
[all]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Thread/DetThruAll/Thms.lean
[goals]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Thread/PoolLawGoals/Thms.lean
[fork]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Conc/EqPoolRunsFork/Thms.lean
[law]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Conc/EqPoolRunsLaw/Thms.lean
[sound]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Conc/TotClSound/Thms.lean
[std]: ../../../Silmaril/SSA/KrishnaswamiTotalSound/Std/TotCl/Thms.lean
[old]: krishnaswami-det-thru-all.md
[induction]: krishnaswami-sound-in.md
[inclusion]: ../../../Silmaril/SSA/KrishnaswamiEqEffect/SC/Std/TotCl/Thms.lean
[map]: ../../../tests/ssa/total-sound/names.tsv
[client]: ../../../tests/ssa/krishnaswami/TotalSound.lean
[audit]: ../../../tests/ssa/krishnaswami/TotalSoundAudit.lean
