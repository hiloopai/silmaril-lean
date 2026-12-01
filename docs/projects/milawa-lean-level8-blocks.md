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
includes the original predecessor history. The switch path has no
Level 8 installation entry point. [Staging and source pins][parent]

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

The checkpoint matched 383 ordered VERIFY or DEFINE records from
9,391 through 9,773. The first pending record at that checkpoint was
VERIFY 9,774, `LEMMA-FOR-FORCING-LOGIC.PROOFP-OF-GENERIC-EVALUATOR-BLDR`,
with command SHA-256
`ca9b526bab25627daabf71438bc93b1682093676a0b0ee6802fdf4919b5b63aa`
and proof SHA-256
`9e5ee7ac1a5369789212a4fd2fa5e4dd80520dc284e20f0f1af11576af56cac8`.
The original 45-minute wall cap was extended to 9,000 s after 9,766
accepted, in the same process with the original memory and disk bounds.
Fidelity at 10,628 remains pending at this checkpoint.

The independent standalone positive through SWITCH 10,629 is already
verified. This follow-up covers Lean predecessor admission and leaves
the Level 8 install controls and native checker open. Levels 9–11 and
the terminal user export are outside this slice.
[Standalone terminal receipt][standalone]

[parent]: https://github.com/hiloopai/silmaril-lean/blob/276a9b86dc330aad50c44f10165c9ac736e86d90/docs/projects/milawa-lean-level8-fidelity.md
[reference]: https://github.com/hiloopai/silmaril-lean/blob/ad3d4dfe62d0d751f1c3b52a948d1a2a577df0e1/docs/projects/milawa-level8-switch.md
[predecessor]: https://github.com/hiloopai/silmaril-lean/blob/52e47d13149bf7edcbff14b2827ea97a750e4173/docs/projects/milawa-lean-level7-switch.md
[standalone]: https://github.com/hiloopai/silmaril-lean/pull/6639#issuecomment-7299041459
