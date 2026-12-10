# Fair-round matching across an Example 18 peer fork

`Fork.Fair.match_rounds` matches a fair target run with a fair source
run on the actual append-capable pools. It groups a positive number of
contiguous target rounds into each source round. The groups start at
zero and advance in order. Their concatenated schedules align at the
same physical indices, and their endpoints carry the current footprint
policy and pool relation. The premise is source safety for every
reachable pool in the actual growing runtime, as in the finite theorem.
[Statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Fork/Fair/Thms.lean)
[Finite safety and returns](pldi25-example18-finite-fork.md)

## Frozen round rule and old indices

Simuliris takes the active set from the pool at the start of each
round. Its pool step replaces the selected expression and appends
spawned expressions in order. Old slots that are omitted from a
schedule retain their lookups, even if a different slot spawns.
The frozen fairness proof carries delay evidence into a coinductive
pool simulation. This model uses natural ranks and synchronous returns
to discharge the finite waiting obligations for its restricted
relation. The fixed Lean scheduler uses the same round coverage
rule and groups contiguous intervals, but its omitted-slot rank
comparison uses a fixed length. Across birth the new slot can
have positive rank where there was previously no slot.

`match_ranked_steps` bounds rank only at indices already present at
the start of a finite interval. An omitted source index has
nonincreasing target rank. If the target selected that old index,
the rank strictly decreases. If a whole source match is empty,
no target fork could have occurred, since a fork requires one
source selection. The target length is then unchanged, and the
sum of the old ranks decreases strictly for a nonempty target
interval.

## Reblocking and birth obligations

The proof chooses a finite match for each actual target round
and obtains safety at the matched source endpoint by concatenating
actual source prefixes. An active source slot is active on the
target because the related pools have equal lengths and target
returns have synchronous source returns. The target's fairness
therefore selects it in that round. If the source omits it, the
source lookup stays active through all intervening steps, including
a birth at another slot, and its target rank drops. Repeated
omission is bounded by that natural rank. The proof takes a finite
maximum over the source slots active at the start of the new
round. It extends through a positive source interval if needed.
Infinitely many empty source intervals would contradict the
strict total-rank decrease with no growth. This produces nonempty
source schedules covering all slots owed at each source boundary.

A finite schedule that never selects the pending parent preserves
its fork certificate on both pools and matches without selecting
that index on the source. A pending parent is already active, so a
fair round starting with it must select it at a finite position in
that round. `match_birth` splits any such actual schedule at the
first selection. It matches the nonfork prefix, pairs the exact
fork at that physical index, and matches the settled suffix. The
two pools grow by one, and each old slot keeps its activity across
the fork edge itself. The selected parent is still running.

The child has no lookup at the start of the birth round. It owes
a selection at the first later boundary where it is active.
It can already have run or returned before that boundary. If
the suffix never selects it, `child_at_boundary` preserves its
actual appended thread on both sides. The same start-of-round
rule applies when a source round groups multiple target rounds.

The checks use literal aliased InitCall, a disjoint third slot,
and birth at the first or last selection of the schedules
`[1, 0, 2]` and `[0, 2, 1]`. A next round selects all four live
slots, including the child at index 3. A separate round selects
the child twice before its boundary and matches its return, so
the child is no longer active there. A prefix that omits the
fork is checked as well.
[Checked schedules](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Entry/Interleaved/FinitePools/Checks.lean)

The fair-run theorem is conditional on an actual infinite target
run. The admitted caller follows a finite phase machine, and the
callee and peer grammars consist of finite lets, stores, and
returns. There is no looping or recursive callee production.
The finite birth-round theorem and checked schedules use no
infinite-run hypothesis. They apply under actual source safety.
This result accommodates one certified fork and the existing
straight-line callees. Reader fairness, further births, Iris state
interpretation, and contextual refinement are outside its scope.

## Frozen anchors

The archive `coq_artifact.zip` has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
Under `coq_artifact/simuliris/theories`, see
`simulation/language.v:506–521` for selection and append,
`simulation/fairness.v:127–168,202–207,316–363` for activity,
rounds, and delays, and
`simulation/fairness_adequacy.v:540–574,679–692` and
`simulation/adequacy.v:216–231` for fair transfer.
`simulation/closed_sim.v:41–54,235–248` pairs spawns in the
positive source branch, and `tree_borrows/expr_semantics.v:476–477`
gives the fork head.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)
