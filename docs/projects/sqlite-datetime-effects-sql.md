# Ordered SQLite datetime calls

`Effects.SQL.eval` composes the pure SQLite 3.54.1 parser, modifier, finishing
and output stages with the clock and zone effect programs. It receives the
registered function, its ordered SQL values, a build and execution context,
and the current statement cache. It returns an interaction producing an
`EvalResult` and the updated cache. The same `Interaction.Runs` and
`Interaction.run` APIs apply to the composed call. The relation admits
stateful, partial and nondeterministic interpretations.
[SQL header](../../Silmaril/Formats/Sqlite/DateTime/Effects/SQL/Defs.lean) ·
[Pure stages](sqlite-datetime-pure.md) ·
[Effects and source pin](sqlite-datetime-effects.md)

The adapter checks admission first. For `strftime` it materializes the
format before requesting time, evaluates the datetime arguments before
scanning the directives, and distinguishes an omitted time-value from an
explicit NULL. For `timediff` it evaluates the target before the source and
threads the same cache through both. Modifiers run left to right and stop on
the first failed transition. The three bare current-time keywords use
`evalCurrentKeyword` in a full datetime build. Pass the updated cache to the
next call in the same VDBE execution and use `ClockCache.beginStep` at
execution entry. STAT4 calls without a VDBE use its fresh clock slot and
bypass the VDBE purity check. Expression hoisting and the rest of the VM
remain at the caller boundary.

A nonpositive reading yields SQL NULL. Positive out-of-range VFS readings
are rejected by the explicit `now` path. The omitted-time path follows the
C early return, including the zeroed civil output for `date` and `datetime`.
The adapter reports the shared `unsupported .currentTime` result for an
omitted-time `strftime` using a positive out-of-range sample. Its C
formatter can read reset date caches in that case. Argument admission
retains the shared `SqlError.wrongArity` observation for both the configured
argument limit and a wrong function arity. The effects and pure profiles
give the remaining source-definedness and engine limits.

The ordered SQL regressions compare typed output and callback queries with
the pinned C observations for clock-backed calls, clock-plus-localtime
pipelines, early NULL and late format rejection, mapped years, folds, gaps
and a fourth-probe failure. Lean also exercises left-to-right cache and
provenance changes. The executable/relational equivalence applies to the assembled
interaction, and every UTC search within it satisfies the solver bounds. The selected C comparisons
exercise conformance with the release, while the proofs concern the Lean
model and its explicit interpretations.
[SQL regressions](../../Silmaril/Formats/Sqlite/DateTime/Effects/SQL/Tests.lean) ·
[Native fixture](../../tests/formats/sqlite-datetime-effects/native.c) ·
[Baseline native fixture](../../tests/formats/sqlite-datetime/README.md)

```sh
lake build --wfail +Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Tests
bash tests/formats/sqlite-datetime-effects/run.sh
```
