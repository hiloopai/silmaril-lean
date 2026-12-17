# Finding DWARF record starts in a large unit

Use [Framing.Defs](../../../Silmaril/Dwarf/Info/Framing/Defs.lean)
for execution and [Framing.Thms](../../../Silmaril/Dwarf/Info/Framing/Thms.lean)
for proofs. A mark contains the owning unit ID, a half-open extent in the
original logical section and an optional abbreviation code. A missing code
denotes a header. Code zero denotes a null DIE. Only a positive code
denotes a non-null DIE. For [sibling and target checks](legality.md)
on a complete traversal, a sibling link may also name the null marker
at the end of the chain.

For kernel certificates on megabyte sections, see
[packed pages and fixed-width leaf runs](packed.md).

## Start once and keep the checkpoint

Supply the same relocated sections, object number, section domain, profile
and byte order as for [Info](info.md#whole-section-traversal). The domains
are ordinary DWARF 4/5 Info, v4 Types and standalone v5 DWO.
`Framing.start` checks the complete abbreviation section and prepares an
immutable session. `s.begin` starts at byte zero of the selected section.

```lean
open Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing

def findRecord (src : Sections) (goal : Nat) : IO (Option Mark) := do
  let s ← match start .standard .little src 0 .info with
    | .ok s => pure s
    | .error e => throw (IO.userError (reprStr e))
  let mut cp := s.begin
  repeat
    match cp.probe 128 goal with
    | .error e => throw (IO.userError (reprStr e))
    | .ok (.pending, next) => cp := next
    | .ok (.answer answer, _) => return answer
```

A pending result asks for another segment. An answered `none` means the
offset falls inside a record or at or beyond the section end. Errors
stay separate. A backwards query fails. Save earlier checkpoints or marks
if you need to revisit earlier offsets. The probe stops immediately after
reading the record containing the goal, even when the budget is larger.

For streaming, use `cp.advance count s.data.size` until
`s.finished cp.state`. The result is the next list of marks and a new
checkpoint. Both APIs accept zero budget, which cannot advance the scan.
A positive budget limits the number of **records**. Within a unit, a
checkpoint holds the header, a shared table, a depth count and the absolute
next position. A restart may fall inside an open child list. It never
requires an earlier DIE tree. Its provenance proof is erased at runtime.

The byte arrays and complete abbreviation tables remain resident. A reader
temporarily decodes the attributes of one DIE before discarding them. The
budget does not bound the byte length or memory cost of a single DIE. Table
and code searches use lists. `s.scan` collects the entire list of marks
when that is useful.

## What counts as evidence

| Contract | Meaning |
| --- | --- |
| `start_sound` | The original logical sections are present and the tables satisfy the same complete, zero-based abbreviation grammar as strict traversal. |
| `Reached`, `prefix_path` | A raw state must be reached from zero by checked chunk equations for one session. A serialized position and depth alone are insufficient. |
| `chunk_add`, `chunk_total` | Splitting a count at the same goal preserves marks, final state and errors. Every reached state can resume for any budget and goal if the whole scan succeeds. |
| `probe_answer`, `chunk_answer`, `probe_pending` | An answer follows from the consumed prefix alone. A pending probe advances by at least the budget in bytes and has yet to pass the goal. |
| `frames`, `answer_bytes` | Header images, table starts, payloads and nesting transitions back the marks. Their spans partition the prefix. Pair with `start_sound` for the original abbreviation bytes. |
| `answer_unique`, `answer_scan` | Any two checked answers agree, including when the suffix is unreadable. A successful whole scan gives the same answer. |
| `strict_scan`, `lookup_map`, `answer_strict` | Every successful strict traversal gives a successful framing scan with the same projected records. A checked prefix answer equals `(idx.atStart goal).map project` on that input. |

For finite kernel certificates, check `s.chunk st count goal` against
a concrete list of marks and a concrete next state. Compose these
equations with `Reached.zero` and `Reached.next`. Apply `chunk_answer`
when the last chunk starts at or before the goal and ends past the goal
or at a finished state. The [kernel client](../../../Silmaril/Dwarf/Info/Framing/Tests.lean)
proves the start of a DIE at offset 13 this way. The same input fails a
whole scan because byte 19 uses an undeclared code.

## Opaque names and scope

[DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf) and
[DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf) §§7.1 and 7.5 specify the
attribute user range and standard forms. This consumer follows the
[contiguous-table rule](https://dwarfstd.org/issues/230329.1.html)
and the [indirect implicit-constant correction](https://dwarfstd.org/issues/221114.1.html).
The [GNU attribute numbers](https://github.com/llvm/llvm-project/blob/llvmorg-19.1.7/llvm/include/llvm/BinaryFormat/Dwarf.def)
include `DW_AT_GNU_locviews` at 0x2137 and `DW_AT_GNU_entry_view` at 0x2138.

For a full v5 traversal with these attributes, use the
[optional GNU view profile](gnu-views.md). Its companion check is
separate from framing and does not interpret location views.

After strict table scanning fails, the framing reader permits opaque
attribute names in 0x2000–0x3fff inclusive. It accepts standard declared
forms or indirect selectors. Each actual payload still requires a form
supported by the unit version. Vendor forms and tags remain unsupported.
The table must be readable in its entirety under v5 or v4. As in strict
table scanning, if neither version succeeds the v5 error is reported.

Successful framing does not grant an attribute class, resolve a location
view or prove a statement about program state. It checks the unit and
DIE boundaries, root tag and open child lists. It omits the strict unit
checks for attribute compatibility, skeleton attributes and primary
type offsets. No vendor semantics were added to `Info.decode`,
`Traversal.decode` or the Wasm adapter. The inheritance, link and
signature checkers still require independent evidence. A prefix answer
does not certify unread DIEs, later units or the existence of a valid
completion. The unit length must fit within the supplied section even
for a prefix query.

## Reproduce

The [runnable client](../../../examples/dwarf/Framing.lean) compares
whole and three-record scans on small examples. The
[compiler test](../../../tests/dwarf/framing.py) checks both GNU view
attributes on optimized GCC output and compares Clang inputs to strict
traversal. GNU readelf supplies an independent record sequence for DWARF
4/5 and both offset widths. A single GCC v5 unit with 100,000 members
exercises a late lookup with 128-record budgets. The test streams readelf
output and compares the final member's span and code. These large-input
comparisons are executable tests. The parametric proofs and small
certificates are checked by Lean's kernel.

```sh
lake build --wfail +Silmaril.Dwarf.Info.Framing.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Info.Framing.Tests
python3 -I tests/dwarf/framing.py
```

See [Info's regression commands](info.md#reproduce) for the joint axiom
audit, strict compiler comparisons and guide checks.
