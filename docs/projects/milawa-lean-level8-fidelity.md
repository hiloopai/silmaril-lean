# Original Level 8 predecessor replay in Lean

This opt-in checker extends the active Level 7 slice from #6604 at
`52e47d13149bf7edcbff14b2827ea97a750e4173`. It uses the audited #6639
source export at `ad3d4dfe62d0d751f1c3b52a948d1a2a577df0e1`.
Original 9,391 is VERIFY `RANK-OF-CDR-OF-LOOKUP-WEAK`. The original
proof has 498 stored nodes, 599 child edges and six
`CLAUSE.SPLIT-BLDR` nodes. The predecessor's isolated `SPLIT-CONTROL`
remains an ephemeral switch check and takes no ordinal in the source
suffix. The upper endpoint is fidelity VERIFY 10,628 under Level 7.
[Lean predecessor][parent] · [Audited source export][reference]

| Original record | Command SHA-256 | Proof SHA-256 |
| --- | --- | --- |
| 9,391 | `a8de4559d4d2f742f78477714f57efef322260fcd62c4d93a9b483cf71352cc6` | `2109ee206983a2cd3238481826f2e7f9fc7f0da17d482286fe62f011938b1c16` |
| 10,280 | `1319c3ad6bc9aa27639135a3263995f3eeb53d25058eb3c2c574f8f980e106e6` | `61b8545b203f40d1afe74d58ace516f692c2f1b5deadcc0728b67e0901751768` |
| 10,628 | `31fb06cb1ccba3db00e48547be5a09d9267b220194346e224fb2c82fbc41f3ad` | `e3a3bfffe84c5ddb1ae0f4d814cb6069d4de6efbf524a478823342ba8a8a0904` |

## Source guard and checked proof graph

The new guard checks the four extras in source order, a proper nonempty
clause, every term's arity and the exact original conclusion. It
computes residual formulas in Lean and compares the whole ordered list
with the actual children. No lift and positive lift budgets through ten
cover the limits used in this export. A zero split limit runs the
unlimited frontier. Positive split limits retain the source cutoff
and left-reversal order. Lifting tests descend into function arguments
and lambda actuals, with duplicate tests and the source budget order.
Cleaning retains the last literal occurrence, eliminates subsumed
clauses and restores the raw frontier when it detects an absurd clause.
Enabled unbounded lifting and higher lift budgets fail closed in this
slice. The source differential tests cover these boundaries.
[Typed frontier](../../opt-in/milawa/Silmaril/Logic/Milawa/Level7/Frontier/Defs.lean) · [Source splitter][split] · [Source cleaner][clean]

The pinned `level6-symmetry` image has the Level 5 high builders and
the still-expanding `CLAUSE.SIMPLE-SPLIT-BLDR`. It supplies one
candidate recipe per source split in DAG postorder. The source producer
uses ordinal premise markers and writes compact graphs. Lean resolves
each marker to the corresponding original child index and requires the
identical formula. It splices every stored recipe node, checks each
local reference against earlier indices, and preserves sharing within
the recipe. The inherited lowering and baseline graph checker validate
the resulting graph in the actual context. The final root must have the
original conclusion. Candidate bytes, source diagnostics and graph
hashes confer no proof authority.
[Recipe producer](../../tools/milawa/level7-split-recipes.lsp) · [Graph splice](../../opt-in/milawa/Silmaril/Logic/Milawa/Level7/Defs.lean) · [Level 6 image][image]

`graph_derivable` and `restricted_verify_derivable` give baseline
derivability of accepted roots. `restricted_define_derivable` gives
baseline derivability of each ordered termination obligation under the
temporary arity extension, before adding the defining equation. The
baseline model retains its primitive evaluation and induction
compatibility assumptions.
[Admission theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/SixthSwitch/Thms.lean)

## Reproduce from the seed

Prepare one external ACL2 source checkout and audited Levels 4–8 as
described in the source reference stack. The pinned archive is ACL2
8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The runner checks
the Level 8 raw index, manifest, literal and repaired stream digests
and each staged proof before replay. The repaired history contains
the two explicit Level 4 replacements at 5,722 and 5,723. The literal
reference fails at the missing 5,722 path.
[Reference and runtime commands][reference] · [Repair provenance][repairs] · [Input pins](../../tools/milawa/level8_prefix.py)

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
TMPDIR="$scratch" python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" --level6-audit "$audit6" \
  --level7-audit "$audit7" --level8-audit "$audit8" --level8-through 9391
```

The public driver checks events 1 onward with the existing seed and
rechecks the 9,389 fidelity and 9,390 switch before giving its live
state to the suffix. It accepts an endpoint in 9,391–10,628 and has
no Level 8 installation command. Write scratch outside the repo and
allow space for about 3 GiB of predecessor inputs plus the selected
candidate graphs. Use the small endpoint above before staging a large
range. Each source recipe worker has a 300 s cap per batch. The default
uses one worker. `--level8-jobs` permits concurrent batches when the
machine has memory for them.

## Differential and ordered evidence

The warnings-strict opt-in build and the previous 19 Level 7 controls
passed. The new 16 source fixtures cover positive and negative IF,
double negation, trivial branches, cleanup, bounded split and lift,
repeated tests and residual order. Destructive cases change the proof
context, marker slot and formula, remove or add a recipe, and attach an
invalid node outside the recipe root. A forward recipe edge also fails.
The theorem audits use only
`propext`, `Classical.choice` and `Quot.sound`.
[Lean fixtures](../../tests/milawa/Level7Frontier.lean) · [Source fixtures](../../tests/milawa/level7-frontier-reference.lsp)

```sh
repo="$PWD"
export SILMARIL_LEVEL8_FIXTURES="$scratch/level7-frontier.cases"
(
  cd "$milawa/ACL2/bootstrap/level7"
  status=0
  timeout --kill-after=5s 30s ../../acl2-images/level7-symmetry \
    < "$repo/tests/milawa/level7-frontier-reference.lsp" > "$scratch/acl2.log" || status=$?
  test "$status" -eq 44
) && lake env lean -DautoImplicit=false -DwarningAsError=true \
  --run tests/milawa/Level7Frontier.lean "$SILMARIL_LEVEL8_FIXTURES"
```

A separate native run from the seed checked all ordered events through
9,440, including the first 50 original events under Level 7. It used an
earlier candidate recipe producer and exited 0
after 3,170.17 s and peaked at 15,372,922,880 bytes sampled process-group
RSS. The trace SHA-256 is
`2a7375f7ced482966ea13bef010203319c5cee0ab196cfb3dec80c70c1d77862`.

The longer local linked run used the observed complete #6604 seed run as
its starting provenance. It reconstructed a candidate from the pinned
commands, reran the fidelity and switch tail including both negative
controls, and compared all 11,810 typed receipt rows structurally
with the earlier checked output before proceeding. The comparison
covered ordered arities, axioms, theorems, raw definitions and both
model flags. Acceptance of the suffix used that structurally matched
live state. The public driver starts from seed separately.
[Earlier checked replay][parent]

The first 300 compact-recipe records checked in order through 9,690.
A clean staging smoke reproduced all six compact 9,391 recipe files
byte for byte from the longer linked run.
Original 9,391 took 54 ms. The first positive split limit in original
9,682 took 10.44 s for the whole event. The linked run exited 0 in
31.22 s with 1,144,582,144 bytes peak sampled process-group RSS.

The linked whole-graph run then checked all 375 records through
9,765 in 211.31 s at 17,388,802,048 bytes peak sampled process-group
RSS. Most of that time was VERIFY 9,751, which took 147.84 s.
The next original command is 9,766, with command SHA-256
`4cf4c7a743af3164a7f8916a80ee47bf4486037524dd129c0e0c1cd8a5a6cc7a`
and proof SHA-256
`976a3c29592b7ed5578a40bd4be0f93f99706798d630a2d9ac0df8151e7ecb88`.
This graph has 227,006 original nodes and 483,002 premise edges. Its
9,497 recipe candidates occupy 575,217,027 bytes on disk. The
whole-graph attempt exited 1 with `INTERNAL PANIC: out of memory` after
254.29 s at 21,963,116,544 bytes peak sampled group RSS under a 24 GiB
address-space limit. The run reached the start of VERIFY
`LEMMA-FOR-FORCING-LOGIC.APPEALP-OF-GENERIC-EVALUATOR-BLDR`. That is
the first unresolved ordered Lean record. The next scaling step is to
check and release bounded recipe blocks, with a Lean proof that each
cross-block premise names a conclusion already derived in the same
context. The current checker retains the whole graph.

The isolated 10,280 profile used an explicitly projected context
through 10,279. Its 174 guards computed the exact ordered residuals,
including the 1,408-child node in 1.20 s. Compact recipes expanded to
105,968 spliced nodes and a 1,168,170-node baseline graph. The baseline
check took 3.86 s. The complete probe took 15.45 s and peaked at
813,105,152 bytes sampled group RSS. This is a context-conditional
measurement pending the ordered run. A full baseline source expansion
of the fan-out node hit a 120 s cap. The Level 5 recipe route generated
all 174 recipes in 4.93 s at 530,012 KiB peak RSS.

Source staging produced all 75,746 candidate split recipes for the
1,238 records through 10,628. Ordered Lean admission of fidelity at
10,628 remains open. The independent SBCL positive accepted the
repaired continuous stream through 10,629 in 9,252.14 s at
1,068,933,120 bytes peak sampled group RSS. [Standalone terminal receipt][standalone]

[parent]: https://github.com/hiloopai/silmaril-lean/blob/52e47d13149bf7edcbff14b2827ea97a750e4173/docs/projects/milawa-lean-level7-switch.md
[reference]: https://github.com/hiloopai/silmaril-lean/blob/ad3d4dfe62d0d751f1c3b52a948d1a2a577df0e1/docs/projects/milawa-level8-switch.md
[standalone]: https://github.com/hiloopai/silmaril-lean/pull/6639#issuecomment-7299041459
[repairs]: https://github.com/hiloopai/silmaril-lean/blob/f883fd8e16b011524e6e91ab3aee3a1c7a7d15f6/docs/projects/milawa-level4-switch.md
[split]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/split.lisp#L166
[clean]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L1453
[image]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/bootstrap/level6/make-image.lsp
