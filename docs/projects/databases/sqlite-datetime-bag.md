# SQLite Julian-day function bag

The one-member bag relates the retained x86-64 `validJulianDay` body to its
checked register IR. The linked cut starts at `computeYMD+0x1d`, executes its
relocated `CALL`, runs the leaf, and stops at the return to `computeYMD+0x22`.
[Leaf adapter](../../../Silmaril/Elf/Corpus/SqliteJulianDay/Bag/Thms.lean) ·
[Linked cut](../../../Silmaril/Elf/Corpus/SqliteJulianDay/Bag/Call/Thms.lean)

The integration uses the finite linking and validation API and the checked
x86 leaf for the same artifact.
[Function bags](../compilers/function-bags.md) · [SQLite datetime assembly proof](sqlite-datetime-assembly.md)

## One-member bag

The exact symbol and byte extent are for the [pinned retention ET_REL object](sqlite-datetime-assembly.md#artifact-and-replay)
with SHA-256
`fbd4a51a969ab7b20867a8550782b6b23edfcfd3ab4417db426ef0ec03143fa5`.

| Bag member | Component and symbol slot | Section-relative extent | File extent |
| --- | --- | --- | --- |
| `validJulianDay` | `(0,25)`, local STT_FUNC | section 20, `[0,0x14)` | `[0x3c8,0x3dc)` |
| `computeYMD`, added for linking | `(1,1079)`, local STT_FUNC | section 726, `[0,0x130)` | `[0x13bb8,0x13ce8)` |

The two owner numbers designate separately selected components within the
same object. The one-member assembly and IR bags have the same ID, the same
ambient `validJulianDay` export (signed i64 in RDI, C int in EAX with the
full RAX value proved), and empty imports and wires. Their residual lists
are empty within the selected leaf extent. Other sections of the object
remain outside this selection.

For an admitted entry, the native local step is four retirements with no
data accesses and a first `RET` with an eight-byte read at entry RSP.
The target evaluates the four checked register operations and implements
the return in its ABI state update. The reusable bag lift preserves that
ordered, addressed access trace and the full modeled final state. The
existence theorem also gives the `validIJD` result for every RDI word,
interpreted as signed i64, and unchanged memory. Instruction fetch and
data accesses are tracked separately.

## Witnessed call cut

The ET_REL relocation is in section 726 at field offset `0x1e`, with type
`R_X86_64_PC32`, symbol index 24 (local STT_SECTION for section 20 at value
zero), and addend −4. It binds the five-byte window at `0x1d`. At the
checked section bases `0x100000` and `0x100140`, the signed displacement
`S + A − P` is `0x11e`. The relocated bytes are `e8 1e 01 00 00` and
decode as `CALL rel32` with target `0x100140` and return address
`0x100022`. Lean checks the signed field range and nonoverlap of the two
aligned section extents.

The runtime pre-state is already at the CALL. RDI contains the scalar
argument and is preserved by the CALL. The actual x86 step writes its return
address to the readable, writable stack slot at RSP−8. The proof checks that
the write preserves the executable leaf mapping, establishes the SysV leaf
entry premises, and hands the state to the one-member proof. Both linked runs
produce the ordered eight-byte store and eight-byte load at that slot, return
with the original RSP and `validIJD` in RAX, and preserve memory outside the
slot. The assembly run uses the native leaf. The IR run uses the same native
CALL handoff followed by the leaf's register IR.

Flattening resolves only `computeYMD+0x1d:validJulianDay`. The ambient leaf
export and the `computeYMD+0x12b:datetimeError` tail port survive, with the
tail's effect allowance left to the caller of the theorem. Six data
relocations also remain in the binding manifest. The `isDate` call field
at `+0x141` and `.eh_frame` reference at `+0xd4` are inventoried incoming
references. Execution before the CALL (including the iJD record load) and
execution after its continuation (including either branch of the EAX test)
are outside the admitted cut.

## Scoped call dominance

The dominance theorems project internal calls from the same checked link
witness. An edge requires a wire in the flattened shape and both endpoints in
its member list. The synthetic root admits one entrance, at the
`computeYMD+0x1d` CALL cut. The exact dominator tree has the synthetic root as
the parent of `computeYMD`, and `computeYMD` as the parent of `validJulianDay`.
[Lean theorems](../../../Silmaril/Elf/Corpus/SqliteJulianDay/Bag/Call/Dominance/Thms.lean)

The flat shape retains the `datetimeError` tail import and the ambient
`validJulianDay` export. Admitting the retained export as an independent
entrance gives the path from the synthetic root directly to `validJulianDay`,
which bypasses `computeYMD` with the same internal wire.

`Call.linkedCut` supplies the execution evidence for the same wire under
`Call.Bound` and `Call.Ready`. The tree describes paths in this scoped witness.
The rest of `computeYMD`, its unresolved relocations, and other SQLite call
paths lie outside the tree's scope.

## Replay and premises

Use the GCC and binutils profile in the [retention build instructions](sqlite-datetime-assembly.md#artifact-and-replay).

```sh
lake build --wfail +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Thms \
  +Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Thms sqlite-pure-propose
python3 -B tools/sqlite-pure-leaf/julian-day.py /tmp/sqlite-datetime-bag
python3 -B tools/sqlite-pure-leaf/julian-day-bag.py /tmp/sqlite-datetime-bag
```

The first driver rebuilds the unmodified amalgamation twice and pins the
full object digest. The second reads symbol, section and RELA metadata,
extracts raw slices, and writes `datetime-bag-binding.json`. The generated
Lean fixture checks the extracted identities, extents, relocation fields
and bytes by reflection, including a rejected out-of-range relocation.
The executable smoke check also runs the extracted CALL and leaf for the
maximum admitted iJD and for −1. LeanChecker replays the fixture and
targeted proof modules, and the axiom audit allows only `propext`,
`Classical.choice` and `Quot.sound`.

The kernel theorems condition on `LeafBound` or `Call.Bound`, which require
the formal ET_REL parser to select the stated metadata and bytes. The
full-file digest and extraction receipt are host-side evidence. The
one-member theorem assumes an executable leaf placement and a valid SysV
return slot. The linked theorem assumes that the relocated window and
leaf bytes are present at the checked placements, that RIP is at the CALL,
and that the stack slot is disjoint from the leaf and satisfies alignment,
range and read/write permissions. The proof uses the repository's `X86.Ext` semantics. Compiler
correctness, ELF loading, datetime floating-point conversion, host time,
and the separate release's inlined code are outside this theorem.
