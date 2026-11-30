# Opt-in Lean replay to Level 6 fidelity

The opt-in driver keeps Level 5 active while attempting the audited
8,100–8,556 predecessor sequence. This slice adds the five Level 5
methods missing from [#6390][lean5] and checks graph witnesses back to Level 1 at every
accepted root. The inherited Level 4 cutoff remains fail-closed.
The audited [#6402 source reconstruction][reference] supplies the event
and proof bytes. Lean's verdict comes from the Lean checker.

The source is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
The replay stream includes the two explicit repairs at 5,722–5,723.
The literal stream fails opening the path at 5,722. All 457 Level 6
predecessor records have their original paths. [Path audit][repairs]

## Source guards and graph recipes

- The three clause updates require a nonempty ordered list of relation
  proofs after the old-clause premise. They derive the old clause from
  the relation right sides and the new clause from the left sides.
  The IFF method requires `(IFF left right) = T` for every relation.
  The disjoined method checks the same left formula in each relation
  and both clauses. Rotation, literal substitution and reassociation
  preserve the source clause order and repetitions. After every guard
  passes, an unchanged update reuses the exact old clause index. The
  relation nodes still pass through the graph checker. In a mixed
  update, unchanged literals skip substitution and keep the rotations
  needed by the surrounding clause.
  [Clause update implementation](../../opt-in/milawa/Silmaril/Logic/Milawa/Level5/ClauseUpdate/Defs.lean)
- The trace variants validate the typed dotted form, ordered hypbox
  lists, arities, exact source term order and recursive endpoint
  relationships. The hypotheses used by a leaf come from its own
  hypbox. Builders derive the relation first under the selected
  hypothesis, then widen it to the exact hypbox formula. Composite
  traces use checked equality or IFF commutation, weakening and
  transitivity. Contradiction closes the same relation with a
  checked constant or complementary-term refutation.
  [Trace implementation](../../opt-in/milawa/Silmaril/Logic/Milawa/Level5/EqualityTrace/Defs.lean) ·
  [Pinned source](https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms)
- VERIFY tests the exact declared conclusion. A DEFINE's termination
  roots are checked in their declared order under the temporary arity
  extension. The admitted definition is committed only after that
  proof succeeds. The exact 8,556 VERIFY requires the kernel fidelity
  formula and the original proof path. If it succeeds, the Lean theorem
  establishes baseline derivability in the exact preceding context.
  The mode ends at 8,556. [Admission contract](../../opt-in/milawa/Silmaril/Logic/Milawa/FourthSwitch/Thms.lean)

| Pinned input | Command SHA-256 with LF | Proof SHA-256 |
| --- | --- | --- |
| 8,100 DEFINE CLAUSE.FLAG-SIMPLE-TERMP | `7551d50c138c526b02aa1b49968f3d11ee609f0b90f9d0d1c9055b3fbce98cc0` | `ceca880418e387b138470a5dd7971b37fdc7538eadfcfea539f579abc76f98f4` |
| 8,556 VERIFY INSTALL-NEW-PROOFP-LEVEL6.PROOFP | `47a6e63cb2840e94413013ee69ce8c6ef34a0b705aefb9a681e77edf417cb9d9` | `2c5e7529e33dfcce4a6dfb7e48bacd92cfc0f3e3874422734b9ba3df21bb2fcf` |

| Method | First event | First preorder node |
| --- | ---: | ---: |
| `CLAUSE.DISJOINED-UPDATE-CLAUSE-BLDR` | 8,100 | 48 |
| `CLAUSE.UPDATE-CLAUSE-IFF-BLDR` | 8,100 | 2 |
| `RW.EQTRACE-BLDR` | 8,100 | 81 |
| `CLAUSE.UPDATE-CLAUSE-BLDR` | 8,106 | 1 |
| `RW.EQTRACE-CONTRADICTION-BLDR` | 8,338 | 6,798 |

All 25 Level 5 dispatcher tags have recipes or checked lowering. The
fallback remains the Level 4 chain with the inherited cutoff excluded.
The audited suffix has zero occurrences of that cutoff. [Source method inventory][methods]

## Reproduction

Use the generated Milawa checkout and the local #6137, #6258 and #6402
audit directories. This mode stages only SHA-pinned records and proof
files, then starts a sequential check from the seed. A shorter boundary
from 8,100 through 8,556 is also supported. The staged corpus and
native executables stay in scratch. The staged repaired history
through 8,556 has SHA-256
`bae5057f96e4579440eb4d048468c5823ad4c976fe62ff64392a81149526542b`.
The #6402 Level 6 file manifest has SHA-256
`763ef19758624186ea62ca91f8e1d986d4015310c09bb0cf76c6c66a26d0a5f7`.

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
python3 -I tools/milawa/check_level5.py "$milawa" "$audit4" "$audit5"
python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" --level6-audit "$audit6" \
  --level6-through 8556
```

The measured ranges reuse the verified #6390 boundary. A candidate
history is projected from the exact ordered headers for each range.
It becomes ordered evidence only after comparison at all preceding
range boundaries. Those joins compare the ordered arities, axioms,
theorems, definitions and both model flags. Accepted proof output at
each boundary must equal the projection used for the next range.
The exact 8,098 and 8,099 tail controls are rechecked from the linked
boundary. The witness contract is contextual baseline derivability
with the inherited interpretation assumptions for primitive evaluation
and induction. A structural comparison covers the model flags at
each join. [Earlier checked history][lean5]

## Checks and resources

The strict opt-in build passed. The 282 source differential cases cover all
clause-update variants and each trace submethod, with altered order,
wrong operands, malformed tails and hypboxes, absent arities and
changed theorem context, including a missing relation proof whose
clause would be unchanged. The prior nullary-lambda witness and one
source-positive cutoff rejection remain in the suite. The Level 4
regression passes 319 source cases. The checked graph and admission
theorems use only `propext`, `Classical.choice` and `Quot.sound`.

The original 8,100 DEFINE has 515 encoded appeal nodes and five ordered
termination roots. With identity clause updates sharing the checked
clause, the Level 5, Level 4 and baseline graphs have 908, 1,768 and
3,694 nodes. The linked check took 2.40 s and peaked at 106,100 KiB RSS. A separate
phase and destructive diagnostic rejected a dotted trace leaf, a
missing right hypbox, reordered IFF relations, a missing theorem and
a reorder of the DEFINE roots.

Successive range joins use the original and optimized recipe builds.
At 8,287, identity sharing reduced the baseline graph from 3,275,394
to 1,822,449 nodes. The original run hit the 480 s cap at 3,174,824 KiB
RSS. The optimized run joined in 416.89 s at 2,763,324 KiB RSS and
kept the inherited baseline checker. A separate 100,000-node candidate
sample at 8,264 measured 40.94 s with a proved exact axiom/theorem index
and 44.43 s with the existing list-backed checker.

Ordered replay joins 8,100–8,304 onto the checked 8,099 installation.
The first unverified event is 8,305, VERIFY
`LEMMA-FOR-FORCING-LOGIC.APPEALP-OF-CLAUSE.AUX-SPLIT-BLDR`. The
proof path is
`Proofs/level6/thm-lemma-for-forcing-logic.appealp-of-clause.aux-split-bldr.proof`.
The command SHA-256 is
`f8266e1940857d1dc9c91f81503ea5faf7762b2cd60f4cc0570acfabad06b997`
and the proof SHA-256 is
`240c3e353616f63c4783ebfe66e67668bcdf0f054062a392a30ed1e3dab969f2`.
It hit the 480 s cap at 5,206,160 KiB RSS. In a candidate context,
decoding 278,465 source nodes took 10.54 s, Level 5 lowering 0.97 s,
Level 4 lowering 6.44 s and Level 3 lowering 14.91 s. The resulting
3,793,277-node graph spent the rest of the candidate budget in baseline
checking. This leaves the later joins pending.

An independent 8,308 probe ran out of address space under the 12 GiB cap
after 22.08 s at 10,107,120 KiB RSS. With a 24 GiB cap it produced
5,809,818 baseline nodes and reached checking before the 150 s time cap
at 14,983,140 KiB RSS. The measured bottleneck is baseline checking
after recipe expansion. Exact structural sharing of repeated recipes
and their already-checked premises is the next scaling target.

The isolated probes checked all 99 contradiction appeals from 8,338
and one from 8,498. Exact 8,556 checked in 29 ms after projecting the
context, 2.43 s total at 104,248 KiB RSS. These runs supply proof
checks in candidate contexts. Ordered coverage requires every
preceding range. The sequential CLI smoke reached 231 from the seed
in 45 s. Repository-wide `make check` reached dependency building
before its 120 s cap.

[lean5]: https://github.com/hiloopai/silmaril-lean/blob/9d13174e5a3511fe25d569ed83a6c988195f4835/docs/projects/milawa-lean-fourth-switch.md
[reference]: https://github.com/hiloopai/silmaril-lean/blob/4094f3f1e83b742565f24513033d95121b9467f4/docs/projects/milawa-level6-switch.md
[methods]: https://github.com/hiloopai/silmaril-lean/blob/4094f3f1e83b742565f24513033d95121b9467f4/tools/milawa-bootstrap/level6-methods.tsv
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
