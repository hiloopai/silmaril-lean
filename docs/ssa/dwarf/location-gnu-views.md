# Which local value applies when several statements share one PC?

Use the opt-in [GnuViews reader](../../../Silmaril/Dwarf/Location/GnuViews/Defs.lean)
and its [theorems](../../../Silmaril/Dwarf/Location/GnuViews/Thms.lean).
They are also available through the [Location headers](location.md).
This is a GNU extension to ordinary DWARF 5. The standard location and
range readers keep their existing meaning for equal address endpoints.

## Choose the logical point independently

An optimizer can remove assignments without removing their source
states. In the [GCC fixture](../../../tests/dwarf/gnu_views_compiler.py),
three statement rows at function entry have the same address. Before
the first statement the local is 7, before the next it is 19, and
before the return it is the argument in a register. One register
snapshot can serve all three comparisons. The PC alone cannot choose
the intended statement.

A `GnuViews.Point` consists of a PC and a view number. Order them by PC
first, then by view at that PC. The first point of each bounded
description is inclusive and the end is exclusive. A row from
`(pc, 2)` to `(pc, 3)` applies at view 2 of that PC only. A row
from `(pc, 4)` to `(later, 0)` starts at view 4, covers intermediate
addresses and excludes every view at `later`.

## Bind the two byte streams

For a single CU whose GNU packets cover the contribution, the
[whole-section client](location-gnu-client.md) derives the DIE
association and prefix from the three sections. For other layouts,
use the following explicit inputs.

1. Obtain both section-relative offsets, the CU, the initial address
   and the location-list contribution independently. Validate the
   DIE, companion fields and association with the intended local
   outside this API. [RangeLists.sectionCursor](location-ranges.md)
   can select a contribution by a direct location reference.
2. Construct `GnuViews.Input` with the header cursor, CU format,
   section-tagged `views` and `locations` offsets and any `prior`
   lists. The supported layout places the nonempty separate view
   stream immediately before its location list. For earlier ordinary
   lists supply `.ordinary`. For earlier paired lists supply
   `.paired listPos`, the absolute start of the corresponding
   location list. Supply these choices from an independent layout.
3. `GnuViews.decode` checks the header and prefix and returns
   `(locals, rest)` after the selected terminator. Base selections,
   the default and the terminator take no pair. Every bounded row
   takes one pair, including rows with identical address endpoints
   and rows whose expression is empty.
4. `locals.select point` returns all applicable expression blocks.
   A bounded empty expression masks the default. For joint verification
   use `locals.check (some point) frames scope machine base fuel expected`.
   A missing view, mismatched PC or out-of-profile view is an error.
   A disagreement or unavailable complete value gives `.ok false`.

If the caller already has a separately bounded view slice, use
`readPairs` with the **unfiltered** blocks from
[`ByteLists.resolveRows`](location-lists.md). Standard PC-only
normalization may already have discarded the rows that matter.
This lower-level call establishes no section origin or list identity.

## Guarantees and limits

* `readPairs_iff` characterizes the reader by an independent sequence
  of ULEB128 digit relations and exact slice exhaustion. `projection`
  proves that removing the views recovers every original range and
  expression, in order. Extra bytes, missing digits and reversed
  logical endpoints fail.
* `packet_iff`, `packet_bounds`, `packet_rows` and `decode_iff`
  tie both offsets, the v5 header, all preceding lists and the
  selected ranges to their original bytes. The result is conditional
  on the given framing choices. It does not establish their uniqueness
  or that a producer associated the right two streams.
* `atView_iff`, `same_pc`, `zero_pair` and `select_iff`
  characterize selection in logical coordinates. The implementation
  specializes the PC intervals to one view and reuses the
  [piecewise local checks](location-pieces.md). Use the specialized
  intervals only at that view.
* `check_sound` and `verified` require a matching machine PC,
  a live scope, applicable frame and local evidence and agreement
  of every copy. The client supplies the mapping of independent source
  states to views, frame addresses, values and optional layouts.
  None of these facts or memory permissions follow from an attribute.

The contribution reader supports non-split, flat, little-endian v5
with DWARF32/64 initial lengths, zero offset entries and both offsets
in the same relocated `.debug_loclists`. It checks a contiguous
prefix with the supplied context and leaves the suffix untouched.
The adjacent layout is a restriction of this reader. Apply external
size limits. Each view is a 64-bit unsigned number in at most ten
bytes. The existing expression and per-fragment fuel limits apply.
No line-program view reconstruction, entry-view interpretation,
implicit zero-view inference, split-unit offsets, indexed view
streams, GNU v4 or inline code 0x09 are implemented.

## Status and references

* [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§2.6.2, 7.7.3 and
  7.29 specify the underlying standard lists. The
  [errata](errata.md) do not standardize this GNU extension.
* Alexandre Oliva describes the separate stream in
  [Location View Numbering](https://www.fsfla.org/~lxoliva/papers/sfn/dwarf6-sfn-lvu.txt),
  under “Separate Locviews lists”. The reviewed text has SHA-256
  `ac068289c7b6482d8240d6144221002818eaf10aef96f6b856df93bf99d7e389`.
* [DWARF issue 170427.1](https://dwarfstd.org/issues/170427.1.html)
  proposes logical view numbering and an inline representation.
  The committee deferred it. The separate GNU stream is described
  in Oliva's extension notes.
* The [GCC debugging options](https://gcc.gnu.org/onlinedocs/gcc/Debugging-Options.html)
  distinguish `-gvariable-location-views` and the experimental
  `-gvariable-location-views=incompat5`.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Location.SectionTests +Silmaril.Dwarf.Location.Tests +Silmaril.Wasm.Tools.Dwarf.Location.Thms
lake env leanchecker --fresh Silmaril.Dwarf.Location.SectionTests
lake env lean -DwarningAsError=true tests/dwarf/LocationAxioms.lean
lake env python3 -B tests/dwarf/gnu_views_compiler.py
```

The [Lean cases](../../../Silmaril/Dwarf/Location/GnuViews/Tests.lean)
cover preceding lists, default masking, simultaneous copies, failures
and multibyte pairs. The [live client](../../../tests/dwarf/GnuViewsCompiler.lean)
uses Linux x86-64, GCC, binutils, pyelftools and GDB. It compares
the location stream with separately decoded statement rows, source
expectations, the function symbol and stripped register snapshots.
Swapping two pairs preserves the grammar but fails the value check.
These finite tests assume the tools, the statement mapping and the
function-entry ABI.
