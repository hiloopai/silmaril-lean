# Checking DWARF record starts on packed pages

Use [Packed.Defs](../../../Silmaril/Dwarf/Info/Packed/Defs.lean)
for executable code and [Packed.Thms](../../../Silmaril/Dwarf/Info/Packed/Thms.lean)
for the proofs. This is a little-endian reader for the same logical
sections and marks as [restartable framing](framing.md). A successful
packed step implies a released `Framing.Session.step`. The proof does
not assume that a strict decoder or a complete scan succeeds.

## Bind the original bytes

`View.pages size word` uses one natural number per 32 bytes. Byte zero
is the least significant byte of page zero. Page numbers start at zero.
Only the low 256 bits of each word and the first `size` bytes matter.
Fields may cross page boundaries. A page function is total. A producer
must check for missing pages before using a default for a failed lookup.

For a certificate about the packed input itself, use its logical
`View.image` as the original section. The kernel need not expand the
Info array. To make a claim about independently supplied buffers, prove
`View.Agrees` for **both** Info and Abbrev. It means exact equality of
length and of every in-bounds byte. Use `View.check` for bounded
segments, `check_join` to combine adjacent checks and `checked_image`
once they cover the section. `agrees_iff` permits an existing array
equality proof instead. `start_on` then transfers initialization to
the original section map. A matching prefix or checksum alone is
insufficient. The `View.ofBytes` adapter works directly with an array.

## Check one offset

`start p info abbr obj space` expands the abbreviation image once and
checks all tables, with the same opaque-name fallback as framing.
In a concrete proof, check `(tables p abbr).toOption = some ts`
and use `init` to name a machine with those exact tables. `start_ok`
relates that machine to a framing session.

Call `m.probe st count goal` from `Framing.initial`. The budget counts
records. The goal and both endpoints of every mark use original
section coordinates. The outer `none` means a failed check, including
a backwards query. `some (.pending, next)` consumes the budget and
permits another segment. `some (.answer none, next)` means the goal
is interior or outside the section. A hit carries the original owner,
span and code. A missing code denotes a header and code zero a null
entry. A positive code denotes a non-null DIE.

```lean
open Silmaril.Dwarf.Info

example {m : Packed.Machine} {a b : Framing.State} {n k goal : Nat}
    {x : Option Framing.Mark}
    (first : m.probe Framing.initial n goal = some (.pending, a))
    (last : m.probe a k goal = some (.answer x, b)) :
    Framing.Answered m.session goal x :=
  (Packed.probe (Packed.probe .zero first).1 last).2.1
```

Check the equations separately. The proof of `probe` recovers an
original `Framing.Path` for each segment and reachability of the next
state. `Framing.answer_bytes` supplies the independent byte witnesses
and tiling from zero. When strict traversal also succeeds,
`probe_strict` identifies the answer with projected `Traversal.Index.atStart`.
For an independent section map, use `Framing.answer_strict` with
`start_on` and the same prefix answer.

## Dense fixed-width leaves

`jump` avoids repeated kernel evaluation of the same declaration.
Start with a reached state in an open child list. Check that
`leafWidth active code = some n` and supply `Codes` evidence for
every single-byte code at the proposed stride of `1 + n`.
`checkCodes_iff` and `codes_join` allow finite checks on consecutive
segments. An arithmetic proof of the code positions works too.
The end must lie strictly before the unit limit, leaving room for
the child-list terminator. The theorem yields a reached state at that
end. Payload bytes may vary. Multi-byte codes, selectors, variable
widths, roots, entries with children and nulls require ordinary steps.

## Scope and costs

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) and
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§7.4–7.5 specify the
length, header and form layouts. The reader follows the
[contiguous-table rule](https://dwarfstd.org/issues/230329.1.html)
and [indirect implicit-constant correction](https://dwarfstd.org/issues/221114.1.html).
It covers DWARF32 and DWARF64 ordinary Info, v4 Types and standalone
v5 DWO. The raw header is checked against its image before it can
authorize a step. The independent `replay` theorem for raw header
images also holds for big endian. The executable packed reader only
handles little endian.

Fixed fields and block contents need only bounds checks. The kernel
still checks block lengths, LEB digits, indirect selectors and inline
string terminators. Long strings, large abbreviation sections, page
lookup cost and long unsegmented reductions can dominate work.
An independent array comparison costs at least one check per byte
when using `View.check`. Theorems give soundness on success. They
make no claim about an unread suffix, attribute meaning, reference
targets, vendor location views or agreement with program state.

## Reproduce

The [block client](../../../Silmaril/Dwarf/Info/Packed/BlockTests.lean)
checks 128 length-prefixed blocks and reaches offset 1,048,589 in
two reductions. The [dense client](../../../Silmaril/Dwarf/Info/Packed/DenseTests.lean)
proves an arithmetic code pattern and checks the last of 32,768
leaves at 1,048,557. Both begin with packed abbreviation and header
bytes. Both Info sections exceed one MiB. The dense proof does not
reduce the recursive reader 32,768 times.

The [Linux benchmark](../../../tests/dwarf/packed_bench.py) runs
single-threaded Lean on each source three times and reports wall time
and peak resident memory. Measurements include startup and elaboration.
They exclude conversion or comparison of an external megabyte buffer.
The [negative vectors](../../../Silmaril/Dwarf/Info/Packed/Tests.lean)
check page crossings and mismatched bytes. The
[compiler comparison](../../../tests/dwarf/framing.py) uses a
[runnable packed client](../../../examples/dwarf/Packed.lean) that
compares its pages with every original byte. This last check is a
runtime comparison with GNU readelf on GCC and Clang output.

```sh
lake build --wfail +Silmaril.Dwarf.Info.Packed.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Info.Packed.Tests
lake env python3 -I tests/dwarf/packed_bench.py
python3 -I tests/dwarf/framing.py --packed
```

See the [joint axiom audit and regression commands](info.md#reproduce).
