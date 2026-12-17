# Choosing the meaning of a total SC judgement

[**Neel Krishnaswami**][notice] selects hereditary total validity (T⇓)
in *ssa-v2*, Decision 76 at `1fa142a6`. In Silmaril, **opt in by name**. Import
[`Silmaril.SSA.KrishnaswamiTotalMode.SC.Thms`][std] and use
`SSA.TotalMode.SC.sound_std hU h`. Use `sound_std_lvl hU h` on
the same derivation `h` for the earlier level-indexed conclusion.
Neither import order nor an existing name changes the choice.

## What the two readings prove

Names in the table are relative to `SSA.TotalMode`.

| Judgement | `SC.Sem E j` | `SC.SemLvl E j` |
| --- | --- | --- |
| Total region or label | Valid in `scTotCl T`, with the effect clause | Valid in `scTot T`, with the same effect clause |
| Partial region or label | Valid in `scRuns T`, with the effect clause | Same |
| Region or label equation at flag `b` | Semantic equality on runs in `E b` | Same |

For a region the effect is `CEffRegR` at the declared grade.
For a label it is `CEffLabR`. [`Safe`, `Valid` and `Sem`][defs]
share the old judgement carrier. **Write `SC.Safe j` or
`Ref.CJudg.Safe j` explicitly.** Field notation such as `j.Safe`
on that carrier still finds the historical definition. The same
precaution applies to `Valid`, `Sem` and methods on derivations.

For a total triple, [hereditary closure][closures] allows refinement of
a prefix under a supported continuation at a smaller ordinal stage.
It retains run validity. The separate pointwise relation (T↓) uses
an upper tree with an original total triple.

At this pin each [ordinal stage][stage] requires a total step or
prefix refinement even at a part with no fitting start. The later
`lean/SSA/SC/Thread/PoolTotBelow.lean` at
`5f8fd95005f04ba6983abaffe609391fd9468fa3` makes that requirement
conditional on `HasStart`. The `SSA.TotalMode` API keeps the
`1fa142a6` condition.

The [judgement lemmas][judg] relate the two readings to each other
and to interpretations parameterized by a total safety relation.

- `Ref.CJudg.SafeLvl.safe`, `ValidLvl.valid` and `SemLvl.sem`
  are implications. No converse is used.
- `safeT_scTotCl` and `validT_scTotCl` identify the new clauses at
  `scTotCl`. For the [moded relation][soundin] use
  `safeIn_scRunsTotCl` and `semIn_scRunsTotCl`.
- `safeIn_scRuns`, `semIn_scRuns`, `safeT_scTot` and `validT_scTot`
  still identify the **level** reading. `SemIn.validLvl` requires
  the full transfer `ToRuns`.

## Which premises remain?

The [generic `Ref.CDerOn.sound`][generic] takes equivariance, no
invention of names, W1 for support of joins, locality of actions,
valid specifications and action effects, and no blocked primitive
action. It asks for the following facts at each flag where the
corresponding rule is enabled.

| Rule | Required of the interpretation at that flag |
| --- | --- |
| `law`, `det` | `SatOrderIn`, respectively `DetSoundOrderIn`, at `scTotCl T` |
| `eqEffectReg` or `eqEffectLab` | `InOrder` at the premise flag |
| `fixUnif`, `fixUnifN` | `Unif`, respectively `UnifN` |

For pool equality, `sem_pool` and `regT_valid` obtain order inclusion,
hereditary determinism and `UnifN` from the pool. Their `_lvl`
counterparts still take level-indexed determinism. `SatOrder` and
`DetSoundOrder` keep their earlier meanings.

For the standard SC heap, [the laws with fitting starts][local] discharge
the law premise. The one rule hypothesis of `SC.sound_std` is
`hU : ∀ b, R b .fixUnif → (poolEqRuns 𝔸).Unif`.
`SC.regT_std` gives hereditary validity and the effect of a total
region. `SC.reg_std` and `SC.Std.CEq.sound_std` keep their partial
and equation statements. The switch adds no typing rule for
read-only strengthening in total mode.

## From an equation to a schedule

Apply `SC.run_tripleTotal_below_std hU heq ht hPre` to closed
regions `r` and `r'`. Derive `r = r'` at either flag and type
only `r'` in total mode, at the same entry and with exit assertion
`obs(⊤, ∅) ∗ Q`. The equation may use a different exit assertion
and grade. Every admitted physical input must satisfy the entry with
empty tokens and `obs(⊤, ∅)`. The `_noUnif` form takes exclusion
of `fixUnif` at both flags.

The proof transfers hereditary validity along the equation and
applies the [closed SC end theorem][end] to `r`. The framed total
triple rules out faults, divergence and blocking. Its
`Machine.plus (exitPostT Q)` allows extra heap resources beyond the
part satisfying `Q`.

In the [named client][client], `typed` derives a total allocation
and free. `modern`, `legacy`, `oldField` and `label` exercise
both readings. `actions` identifies the two actions in the
denotation. `transitions` executes each heap step, and `returns`
exhibits a schedule returning 7 with the **whole heap empty**.
Separately, `byEquation` and `byEquationLvl` obtain the same
scheduler triple for allocation, read and free by typing a constant
exit. Only `fixUnif` is disabled.

## Source and compatibility

Krishnaswami wrote the calculus, proofs, programs and equation.
See `notes/concurrent/invariant-safety.md` §7.12, “The switch of
the total mode”, and `notes/concurrent/total-runs.md` §§9, 10.4.2
and 10.7. Silmaril supplies the additive namespace, header split,
proof reuse, clients and audit. This component covers SC only.

| Revision | Git tree for `lean/` |
| --- | --- |
| `488dd80e56e92af0a1f7b2bed52e6e11b609dd8e` | `9ef83af161d683b2b2eb8bf1a3b3334f06bf8c44` |
| `1fa142a65bbc71a2af6027c6ee2c1b26ea4eb172` | `dbf6eaa6d063ba7b3c85ebf5bd982ee4b632ed23` |

The [16 changed SC files][files] include a comment change in
`Conc/JudgSem.lean`. The [name map][map] replaces **exact keys**
in the preceding maps. Its 32 entries comprise 14 level renames,
16 hereditary definitions and theorems, and the two scheduler
statements with their new proof route. All other surviving keys
retain their owners. Do not use the new prefixes to rename the
shared carrier or its constructors.

Eight old keys disappear from the selected source inventory.
`SafeByThread.safe` and `SemIn.valid` become `safeLvl` and
`validLvl`. The four conditional `sound_std_of…` forms gain
`_lvl`. The hereditary `sound_std_totCl` and `regT_std_totCl`
give way to `sound_std` and `regT_std`. Earlier Silmaril names
remain available, including the [level proof][effects] of the
scheduler theorem and both [conditional][previous] and
[fitting-start][local] hereditary proofs.

## Check the API

The [audit][audit] verifies the owners, the level renames, the
scheduler signatures and their changed proof dependencies. It
traverses definitions and proofs for transitive axioms, including
the client when passed `Client`.

```sh
t=tests/ssa/krishnaswami-total-mode-sc
targets=$(sed -n 's/^import /+/p' "$t/Client.lean" | paste -sd ' ')
make check CHECK_TARGETS="$targets"
d=$(mktemp -d)
lake env lean -DwarningAsError=true -DautoImplicit=false -R "$t" -o "$d/Client.olean" "$t/Client.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"
  lean -DwarningAsError=true -DautoImplicit=false --run "$2/Audit.lean" Client &&
  leanchecker --fresh Client' _ "$d" "$t"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[std]: ../../../Silmaril/SSA/KrishnaswamiTotalMode/SC/Thms.lean
[defs]: ../../../Silmaril/SSA/KrishnaswamiTotalMode/SC/Defs.lean
[judg]: ../../../Silmaril/SSA/KrishnaswamiTotalMode/SC/Judg/Thms.lean
[generic]: ../../../Silmaril/SSA/KrishnaswamiTotalMode/SC/Sound/Thms.lean
[stage]: ../../../Silmaril/SSA/KrishnaswamiTotalClosures/Thread/PoolTotBelow/Defs.lean
[closures]: krishnaswami-total-closures.md
[soundin]: krishnaswami-sound-in.md
[local]: krishnaswami-local-ends.md
[end]: krishnaswami-hereditary-end.md
[effects]: krishnaswami-eq-effect.md
[previous]: krishnaswami-total-sound.md
[files]: delta-total-mode-sc.tsv
[map]: ../../../tests/ssa/krishnaswami-total-mode-sc/names.tsv
[client]: ../../../tests/ssa/krishnaswami-total-mode-sc/Client.lean
[audit]: ../../../tests/ssa/krishnaswami-total-mode-sc/Audit.lean
