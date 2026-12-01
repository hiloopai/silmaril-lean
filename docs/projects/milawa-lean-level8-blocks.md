# Bounded proof graphs for original Milawa Level 8 records

This follow-up starts at [#6722][parent] (`276a9b86dc330aad50c44f10165c9ac736e86d90`).
The original #6639 export and input manifest still determine the proof
bytes and command order. Original 9,391 remains distinct from the
isolated Level 7 switch control. The linked history includes the two
explicit path repairs at 5,722–5,723. The literal stream's missing path
at 5,722 remains a separate source result. [Reference export][reference]

## Block checking

The opt-in Level 8 predecessor driver reads the compact source recipe
texts and decodes them only where needed. Each block takes at most 128
consecutive original nodes. The boundary collects their backward edges
to earlier blocks in encounter order. It resolves each exact original
node index in the array of previously checked conclusions. Every
within-block edge is also required to point backwards. Premise lists
retain their original order and duplicates.

The block lowers the valid local references through the existing Level
7, 6, 5, 4 and 3 recipes. The boundary's temporary slots must survive
lowering as an exact ordered prefix of markers with the matching
formulas and no children or extras. A source or candidate recipe node
carrying that marker is rejected. The baseline checker checks every
remaining node, including off-root nodes, against the same arity,
axiom and theorem tables. Its initial premise slots are drawn from the
verified prefix. Explicit theorem leaves still require admission to the
original theorem table. The block's ordered roots must equal the
ordered original node conclusions before they extend the verified
prefix. The driver starts that prefix empty for each event and checks
that every recipe was consumed exactly once.
[Block checker](../../opt-in/milawa/Silmaril/Logic/Milawa/Level7/Blocks/Defs.lean)

`Level2.Dag.derivableFrom` derives every returned baseline root from
baseline derivations of the initial slots in the same `Context`.
`Level7.Blocks.checked` discharges that premise by induction from the
empty prefix and proves that the returned list is exactly the original
ordered root list. VERIFY and DEFINE use those results, with DEFINE
checking its ordered termination obligations in the temporary arity
extension. The prior switch control still checks with its original
whole-graph route. Candidate recipe bytes supply neither hypotheses
nor proof authority. Exact facts use the baseline's existing checked
cache. The model retains its existing evaluation and induction
assumptions. [Block theorem](../../opt-in/milawa/Silmaril/Logic/Milawa/Level7/Blocks/Thms.lean) · [Admission theorems](../../opt-in/milawa/Silmaril/Logic/Milawa/SixthSwitch/Thms.lean)

## Reproduce

Prepare the pinned ACL2 8.7 checkout at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204` and the external audit
artifacts as in the parent guide. Use one recipe worker initially. The
runner validates pinned inputs and replays from the seed, so the time
includes the original predecessor history. Use `--level8-through 10628`
to check through fidelity. [Staging and source pins][parent]

```sh
lake --no-cache build --wfail SilmarilMilawa milawa-admission
lake env lean -DautoImplicit=false -DwarningAsError=true \
  --run tests/milawa/Level7Blocks.lean
TMPDIR="$scratch" python3 -I tools/milawa/replay.py --reconstructed "$milawa" \
  --level4-audit "$audit4" --level5-audit "$audit5" --level6-audit "$audit6" \
  --level7-audit "$audit7" --level8-audit "$audit8" --level8-through 9766
```

The test covers exact repeated root order, early and out-of-range
references, a changed reference to a different checked formula, a
forged boundary marker, a missing recipe and a surplus recipe. The
same-formula theorem mutation confirms that the theorem rule still
requires a theorem-table entry for an already checked formula. A
changed recipe slot, changed marker formula and bad off-root recipe
leaf also fail.
The warnings-strict opt-in build, 16 source frontier differentials and
19 predecessor differential cases passed. Axiom audit reports only
`propext`, `Classical.choice` and `Quot.sound` for the block result and
the VERIFY and DEFINE theorems. Layout passed and `make check` reached
compilation before its 65 s cap.
[Destructive fixtures](../../tests/milawa/Level7Blocks.lean)

## Original VERIFY 9,766

`LEMMA-FOR-FORCING-LOGIC.APPEALP-OF-GENERIC-EVALUATOR-BLDR` has command
SHA-256 `4cf4c7a743af3164a7f8916a80ee47bf4486037524dd129c0e0c1cd8a5a6cc7a`
and proof SHA-256
`976a3c29592b7ed5578a40bd4be0f93f99706798d630a2d9ac0df8151e7ecb88`.
Its 227,006 original nodes have 483,002 ordered edges. The 9,497
candidate recipe files total 575,217,027 bytes. Each candidate is
byte-identical between the two staged runs. The normalized manifest
hashes each numbered file in ascending numeric order, using rows
`sha256<TAB>bytes<TAB>name<LF>`. Manifest SHA-256 is
`7bff264697b6d0a71109eb6ca55f8cb59bdb1f5a4636d8575a47a9ad1ca07549`.

In the original linked run the whole-graph checker exhausted memory
at 9,766 after 254.29 s at 21,963,116,544 bytes sampled peak RSS for the
run, under a 24 GiB virtual-address-space cap. A phase probe used an
explicitly projected context solely for profiling. Reading the
10,315,589-byte source proof took 50 ms at 129,888 KiB RSS. Decoding the
original DAG took 6,485 ms and reached 2,739,504 KiB RSS. Eager recipe
decoding then exhausted the same cap before Level 7 splicing, within
57.08 s end to end at 21,340,078,080 bytes sampled peak RSS. The block
route retains the original typed DAG and compact candidate texts, and
releases each decoded recipe and lowered graph after checking its
block. The limit of 128 is on original nodes. The expansion inside
one block can still be large. This event has 1,774 blocks, with a
maximum of 6,369,574 recipe text bytes in one block.

The block run accepted the exact event in 2,164.894 s with
6,643,511,296 bytes of RSS sampled at 0.2 s intervals under the same
24 GiB address-space cap. Reading the original proof and compact
recipe texts took 7.068 s and reached 837,884 KiB RSS. At admission
RSS was 4,222,716 KiB. The time outside the read includes decoding,
exact native guards, lowering and baseline checking.

## Ordered handoff

The measured replay uses a structural join to the earlier observed
#6604 fresh-seed execution at SWITCH 9,390, as in the parent guide. It
compares all 11,810 typed receipt rows in order and rechecks fidelity,
fidelity omission and the identical isolated appeal across the switch.
The runner checks the original suffix only after the full structural
comparison passes. Receipt and stream digests record input identity.
The public reproduction above runs from the seed.
[Checked predecessor boundary][predecessor]

The final linked receipt matched all 1,238 ordered VERIFY or DEFINE
records from 9,391 through the exact fidelity VERIFY at 10,628. Its
trace SHA-256 is
`e20e09a903cc938961e7aa75e24ba76665d38e7630976c04f242dd8b343f7974`.
The checker exited 0 after 6,289.06 s. At 2,405 s, the watchdog
extended the original 2,700 s wall cap to 9,000 s in the same process.
The 24 GiB address-space cap and disk bounds applied throughout. The
combined watchdog samples peaked at 15,343,022,080 bytes of process-group
RSS and 12,629,313,536 bytes of source and scratch disk use. The minimum
free-space sample was 438,718,271,488 bytes. The final transcript reports
1,352 arities, 1,392 axioms and 9,276 theorems.

Measured checkpoints were 9,391 in 77 ms, 9,751 in 136,443 ms, 9,766
in 2,164,894 ms, 9,999 in 681,044 ms, 10,280 in 12,242 ms, 10,285 in
405,781 ms, 10,617 in 417,923 ms and 10,628 in 31 ms. At 10,628 the
command and proof SHA-256 digests are respectively
`31fb06cb1ccba3db00e48547be5a09d9267b220194346e224fb2c82fbc41f3ad`
and `e3a3bfffe84c5ddb1ae0f4d814cb6069d4de6efbf524a478823342ba8a8a0904`.
The next original record is `SWITCH LEVEL8.PROOFP` at 10,629.

The independent standalone positive through SWITCH 10,629 is already
verified. This follow-up covers Lean predecessor admission and leaves
the Level 8 install controls and native checker open. Levels 9–11 and
the terminal user export are outside this slice.
[Standalone terminal receipt][standalone]

[parent]: https://github.com/hiloopai/silmaril-lean/blob/276a9b86dc330aad50c44f10165c9ac736e86d90/docs/projects/milawa-lean-level8-fidelity.md
[reference]: https://github.com/hiloopai/silmaril-lean/blob/ad3d4dfe62d0d751f1c3b52a948d1a2a577df0e1/docs/projects/milawa-level8-switch.md
[predecessor]: https://github.com/hiloopai/silmaril-lean/blob/52e47d13149bf7edcbff14b2827ea97a750e4173/docs/projects/milawa-lean-level7-switch.md
[standalone]: https://github.com/hiloopai/silmaril-lean/pull/6639#issuecomment-7299041459
