# Cutting and replaying SC pool runs

**Neel Krishnaswami** proposes a script construction for uniformity in
[*ssa-v2*][notice], `notes/concurrent/refinement.md` §4.15, “Unif at the
pool”, (T1)–(T3), at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
The SC machine, pool, order on runs and side-by-side simulations are his.
The script, trace recovery and proofs below are original to Silmaril.
The [notice][notice] identifies the public ports and third-party credits.

**For the standard SC heap, any initial set of threads of a known,
sound pool can be separated from its siblings.** A script records what
that set sees. A different run of the set can be joined to the recorded
siblings, with no bound on forks or on the number of steps between reads.
The join requires compatible parts and evidence for the side events.
Agreement on bare label strings alone is outside the theorem.

## Start with the standard heap

Import [`Silmaril.SSA.PoolScripts.Thms`][api]. Names here are in
`SSA.PoolScripts`. The [standard theorems][std] use
`SSA.Designated.SC.Std.model` and `thr` over any infinite atom type
with decidable equality.

- `Standard.scripts keep hk hs` takes `Known E D σ q` and
  `Sound M sem E (D, σ, q)`. The first bounds the initial supports
  and requires a named observer. The second requires fit, absence of
  local faults and supported trees at every reachable state.
  `ValidRuns.valid` and `Valid.sound` supply it from run validity.
- The result gives one initial sibling part and **three equivalences**.
  Finite reachability of any whole configuration and observer state is
  equivalent to a visible word with that endpoint, with final scheduler
  knowledge existential. Infinite marked interaction is equivalent to a
  visible stream with infinitely many original marks. Autonomous divergence
  is equivalent to the finite-tail or infinite-sibling cases below.
- `Standard.replay` takes a prescribed trace, a replacement play, a
  supported initial sibling state and a fitting initial join. It produces
  one schedule with the full ambient letters renamed by the play.
  Persistence, no invention, W1 (support of a join) and equivariance
  follow from the standard heap and formula theorems.

The selection predicate partitions the initial thread, outbox and run-token
maps. The selected pool holds the shared table. The other pool has the
residual part. Each fresh child stays on its creator's side. For a custom
partition use `start_split` with support of the sibling residual part.

## From a run to a script and back

| Step | Public API | Guarantee |
| --- | --- | --- |
| T1 | [`Script`, `Read`, `Visible`][defs], [`literal_move_iff`, `visible_iff`][runs] | Exactly one literal move at each live cursor. For a word or stream, the visible bounds are equivalent to a named equivariant test with supported start. |
| T2 | [`cut_word`, `cut_inf`, `cut_div`][runs], [`cut_schedule`, `record_trace`][schedule] | Split a sound execution. A cut of a prescribed schedule retains every original outside letter and the exact scheduler knowledge at each tick. Record one script position per sibling step or ambient move. |
| T3 | [`Backing.word_iff`, `Backing.stream_iff`, `join_word`, `join_inf`, `join_div`][runs] | A complete literal reading with a backing gives a concrete two-pool run, and conversely. Join at a fitting `JRel` start. The ambient environment can itself be a script. |
| T3 with a specified trace | [`Recording.stitch_trace`, `Prescribed.unique`, `replay_trace`][schedule] | Literal assembly preserves every outside letter. Renamed assembly preserves the mark and takes both endpoints, made and learnt sets and label through the same permutation at that event. |

A [`Pass`][defs] consists of a finite stretch of selected steps, a fit
before the event, the projected move, a fit afterwards, freshness and
the scheduler update. A `Backing` supplies the corresponding sibling
step (`BsThr`) or ambient move (`BsEnv`) between the **same** frames.
The test environment carries neither sibling trees nor ambient states.
The join combines the two witnesses at each event and lets the selected
stretch vary. The earlier [paired runs][pairs] give the synchronized
two-sided presentation.

Taking a sibling result looks quiet to the selected pool. The entry
removed from the sibling outbox determines the original continuation
label, including its part and optional token. This explains why the
full trace is unique given the script **and** backing.

Every test read is marked. In the recording, `outside = none` means a
sibling step and `some b` retains the ambient mark. Only `some true`
counts for `Script.marked`. The [stream client][stream] proves that an
infinite marked test can read exclusively unmarked ambient moves.
For autonomous divergence there are no ambient moves. Either siblings
step infinitely often, or a finite sibling word reaches selected
divergence or a sibling at bottom. A stuck test at a disabled final
cursor only checks the selected pool. `dead_iff` tests both pools for
bottom and rules out steps of either pool and every real ambient move.

## Replacing the selected run

For the third reading of (T1), see [scripts with no permanent names](named-run-scripts.md).
That observer accepts the same runs from the literal start and allows a
cut to resume even when the initial names have been renamed.

The literal test fixes every spelling. `Script.test D` admits
permutations fixing `D`, so the order on runs can quantify over this
test. Cursor keys are the original names used as indices. Their
images are live names. At each read the visible set grows by the made
names and the label's given names. The scheduler's learnt set can be
larger and is recorded separately.

1. [`Backing.visible`][replay] derives the support bounds from a
   supported sibling start, the named observer and machine laws.
   `test_order` applies `LeR` at a fitting one-thread start with
   the specified stop post. `LeRet` uses the empty stop post.
2. `match_word` transfers coverage, an exact ended pool, divergence
   or local stuckness at the literal last cursor. `match_stream`
   uses the infinite-test clause to obtain one coherent play of the
   entire stream. Separate finite prefix witnesses would not suffice.
3. `Backing.agreement` proves that successive permutations act
   identically on the current sibling and observer state.
   `Backing.relabel` and `replay_trace` also accept this condition
   directly for a smaller initial name set.
4. `replace_word` fixes the sibling states, projected labels and made
   sets literally through the endpoint. Extra learnt names may change.
   `replace_stream` preserves infinite ambient marking or sibling-only
   divergence. `Play.agree` gives pointwise agreement on earlier
   exposed names, without requiring one finite permutation for an
   infinite execution.

## Exact histories at a finite prefix

The [history API][hist] returns Krishnaswami pool executions in
Silmaril's [`Pool.PoolTraces.History.Along`][along] relation. Two
different words are available at a cut after `n` reads.

| Observer | Word | Contents |
| --- | --- | --- |
| Selected pool's script test | `w.history D allow n` | All projected labels, each with mark `true`, made names and two script cursors. For the named test, `allow π` means that `π` fixes `D`. |
| Whole pool's original observer | `ambientHistory events n` | Only ambient moves in the first `n` positions, with original marks, labels, made names and observer endpoints. A sibling result collected by the observer appears here as a continuation. |

In both cases the actual transition witnesses still carry the learnt
sets and scheduler updates. The visible words omit the learnt sets.
For a finite test of potential receipt, use `Recording.along` with
the selected stretch up to the instant of interest. Apply
`Script.mem_history` to turn a deposit in this word into a projected
label at some index `i < n`. For a whole-pool test, use
`Recording.along_ambient` and `mem_ambientHistory`. A sibling's own
release can appear in the selected history without appearing in the
ambient one.

Three ways to recover the word of a **different** run are useful.

- **Only a reachable cursor.** For a visible script, `history_eq`
  shows that every path to `π • w.atPos D n` has the history of the
  first `n` templates renamed throughout by `π`. Use
  `reach_history_iff` or `reach_literal_iff` to obtain `Along`
  with the exact selected endpoint, including any trailing steps.
- **Only finite coverage.** `assemble_prefix` and `assemble_literal`
  rejoin at that cursor with a supported backing and an initial
  `JRel`. The proof disables all positions from `n` onwards and
  recovers a finite play. No continuation beyond the reached cursor
  is necessary. The [standard heap client][coverage] obtains both
  literal words from a single `Covers` witness. With `PoolLeR`,
  `replace_history` also transfers the chosen `Finish` observation.
- **One play for all prefixes.** `Play.along` gives the projected
  words. `replay_history` produces **one** whole schedule with an
  `Along` witness at each reached prefix. `Prescribed.history_image`
  proves that its ambient word is renamed throughout by any
  permutation representing the final cursor of that prefix. The
  proof uses support of the side states to recover labels hidden
  by the projection. At a literal cursor the identity permutation
  gives the original word.

These histories let a receipt test inspect earlier labels. They give
no permission to take a resource from a lock or change its payload.
Such a test still needs its own access and validity premises.

**Scope.** These are operational composition results. In particular
the support of a sibling start at the *whole pool's* known names does
not establish separation at the smaller names of a later feedback
round. This development does not derive (NI) from coverage (T4),
assemble all successive round replacements (T5), or prove (O) or
unrestricted uniformity. The numbered assertions of
`notes/concurrent/invariant-safety.md` §7.14 concern a different question.

## Reproduce

The [fork client][fork] cuts a run-valid program returning a fresh
child's id while that child remains live. The [replacement client][replacement]
uses `LeRet` to recover an entire new schedule with renamed letters.

```sh
lake build --wfail +Silmaril.SSA.PoolScripts.Thms +Silmaril.SSA.Refinement.RunBind.Examples
for f in tests/ssa/pool-scripts/*.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f" || exit 1
done
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 PoolScripts
lake env leanchecker --fresh Silmaril.SSA.PoolScripts.Thms
node tests/ssa/krishnaswami/check_docs.cjs
```

The audit's zero counts frozen source topics. It checks all new
declarations and their transitive axioms, including private proofs.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/PoolScripts/Thms.lean
[defs]: ../../../../Silmaril/SSA/PoolScripts/Defs.lean
[runs]: ../../../../Silmaril/SSA/PoolScripts/Runs/Thms.lean
[std]: ../../../../Silmaril/SSA/PoolScripts/Standard/Thms.lean
[schedule]: ../../../../Silmaril/SSA/PoolScripts/Schedule/Thms.lean
[replay]: ../../../../Silmaril/SSA/PoolScripts/Replay/Thms.lean
[pairs]: ../../../../Silmaril/SSA/PoolTraces/Pairs/Defs.lean
[fork]: ../../../../tests/ssa/pool-scripts/Fork.lean
[stream]: ../../../../tests/ssa/pool-scripts/Stream.lean
[replacement]: ../../../../tests/ssa/pool-scripts/Replacement.lean
[hist]: ../../../../Silmaril/SSA/PoolScripts/History/Thms.lean
[along]: ../../../../Silmaril/SSA/PoolTraces/History/Defs.lean
[coverage]: ../../../../tests/ssa/pool-scripts/History.lean
