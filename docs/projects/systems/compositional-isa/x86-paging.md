# Standalone x86-64 paging

The model covers ordinary **single-stage** IA-32e four- and five-level
paging. Its reference is the [Intel SDM, volume 3A, Paging][sdm],
especially the tables for 4-level and 5-level paging, access rights, and
accessed and dirty flags. The Lean theorems concern the profile below.
There is no refinement to a processor, kernel, virtual memory implementation
or ISA execution model.

## Geometry

[Semantic definitions][defs] use the following zero-based levels. Each
aligned 4096-byte table holds 512 eight-byte entries. The root is at
level 3 or 4. Each link descends exactly one level.

| Level | Table | Linear address bits | Bit 7 in a present entry | Page offset |
| --- | --- | --- | --- | --- |
| 4 | PML5 | 56–48 | Reserved | — |
| 3 | PML4 | 47–39 | Reserved | — |
| 2 | PDPT | 38–30 | PS, 1 GiB if set | 29–0 |
| 1 | PD | 29–21 | PS, 2 MiB if set | 20–0 |
| 0 | PT | 20–12 | PAT, always a 4 KiB page | 11–0 |

The [geometry laws][thms] reconstruct the low 48 or 57 bits from the
digits and 12-bit offset. The top digit retains the sign bit. Digits
0–255 and 256–511 at the root select different canonical halves. On
arbitrary raw words, the arithmetic ignores bits above the payload.
These operations alone cannot diagnose a noncanonical input.

Physical addresses are bounded by `2^MAXPHYADDR` independently of the
linear mode. A frame certifies alignment and room for its entire extent.
`slot_bounds` covers all eight bytes. `Frame.translate` adds the low
12, 21 or 30 bits to the aligned base, preserves that offset and stays
inside both the frame and the physical width.

## Entry profile

[Codec.Encodes and decode][codec] interpret assembled words. The
[codec laws][codec-laws] prove both directions of successful decoding,
including the equivalence between fitting the entire frame and clearing
bits 51 through MAXPHYADDR. The profile takes a physical width from
32 through 52, EFER.NXE and 1 GiB page support. PAT is available.
CR4.PSE does not gate IA-32e 2 MiB pages.

- With P (bit 0) clear, every other bit is immaterial.
- Present entries carry R/W, U/S, PWT, PCD, A (bits 1–5) and XD (63).
  XD requires NXE. The semantic execute permission is the complement of XD.
- A link takes its next-table base from bits 51–12. A leaf takes the
  frame base from bits 51 down to the first bit above its offset.
  For huge leaves, bit 12 is PAT and bits 20–13 or 29–13 must be zero.
- Leaves also expose D (6), G (8) and the protection-key field (62–59).
  These are observations. All remaining bits are ignored under the
  profile. In particular, bits above 51 are never physical address bits.
- The decoder reports the first violated check in the order XD, level
  and PS support, huge-page padding, physical width. These labels are
  model diagnostics. There is no claim about hardware fault priority.

## Canonical input

[Linear][linear] selects the shared [virtual address][virt] type by
mode. `Mode.Input` reduces to `Virt48` for `.four` and `Virt57` for
`.five`. Use the corresponding `ofUInt64?` to reject a noncanonical
word before translation. Both 0 and the all-ones word are admissible.
The [linear laws][linear-laws] prove that the conversion to `BitVec 64`
preserves the unsigned value, that `pack` inverts digit and offset
extraction with sign extension, and that the root digit characterizes
each canonical half. A canonical 48-bit word widened to 57 bits keeps
its bits, but its walk starts one level higher.

## Induced map and snapshot walk

The [tree layer][tree] uses semantic flags and pages only. A
`Root p m` selects an absent branch, a page at its legal level, or a
link to a lower tree at each index. `Maps` is the inductive graph of
the partial map. `addressMap m tree v` computes it on a canonical input.
The [tree laws][tree-laws] prove uniqueness, the frame and offset
equations, and constancy of the path, frame and attributes within an
aligned virtual page. The number of links plus the leaf level equals
the root level. A hand-built tree need not respect NXE or 1 GiB
support until related to valid entry words.

The [walker][walk] consumes a validated root table frame and a fixed
`Read p` function. The function takes the physical **byte address**
of a slot and returns an optional assembled 64-bit little-endian word.
`walk4 read root v` takes a `Virt48`, and `walk5 read root v` a
`Virt57`. At each level the walker requests one word at
`base + 8 × digit`, descends only through a link, and stops at the
first leaf or error. It never loads data from the translated address.

| Outcome | Meaning |
| --- | --- |
| `.ok t` | Frame, physical byte, leaf flags and attributes, and link flags in root-to-leaf order |
| `.unavailable` | The snapshot has no word at the selected physical address |
| `.notPresent` | The word was readable and P was clear |
| `.reserved reason` | A present word violated the entry profile |

An error records the level and physical slot address. Unavailable reads
are gaps in the snapshot. The model does not turn them into page
faults. Noncanonical input and protection denial are separate stages.

### Correspondence and premises

The [walk laws][walk-laws] distinguish two statements.

1. For any snapshot, `unfoldTable` collapses all three failures to an
   absent branch. `walkFrom_iff` proves that the partial map of this
   tree retains exactly the successful walk results. `walk_profile`
   and `walk_within_page` need no premise on unvisited slots.
2. For an independently supplied tree, `Represents read root tree`
   requires a readable word satisfying `Codec.Encodes` at **every**
   slot, with matching flags, pages and recursively represented children.
   `Represents.walk_maps` proves the walk succeeds with a given
   translation iff the declarative graph contains it.
   `Represents.walk_addressMap` gives equality of partial functions
   pointwise, including undefined inputs.

`WellFormed` means such a tree exists. It can contain P=0 entries.
The unfolded tree then represents the snapshot, and every walk error
is nonpresent at a level at or below the root. Physical sharing and
self-reference are allowed because each descent decreases the level.
No global validity, injectivity or disjointness of mapped pages follows
from success at one input.

## Permissions and optional postconditions

Each effective U/S, R/W and execute permission holds iff the leaf
and **every** traversed link grant it. Thus one XD bit disables
execution. The leaf alone supplies the PAT selector
`4 × PAT + 2 × PCD + PWT`. Link PCD/PWT describe table accesses.
The result retains G and the protection key without applying a policy
to them.

[Access][access] is optional. `Request.allowed` uses the following
policy after successful translation. User requests require effective
U/S for every operation. Supervisor requests have no U/S restriction.

| Operation | Additional requirement |
| --- | --- |
| Read | None |
| Write | Effective R/W, except supervisor writes with CR0.WP clear |
| Execute | Effective execute permission at either privilege |

`Request.apply?` returns `none` on denial. On success it returns a
new observation with A set on all traversed entries and D set on
the leaf for a write. The [postcondition laws][access-laws] prove
these facts, preservation of existing D on reads and fetches, and
preservation of the physical address and effective rights. This is
a path-local description only. It does not update table words, resolve
aliases, model concurrent modification or specify effects on faults.
The walk itself always returns the original A/D observations.

## Scope and checks

The profile assumes paging is already active in the selected mode.
The root argument replaces CR3 decoding and validation. The model
omits PCID, TLB and paging-structure caches, invalidation, page-fault
error codes and delivery, memory-type resolution, data transactions
and accesses crossing page boundaries. SMEP, SMAP, protection-key
enforcement and CET shadow stacks are disabled. Legacy and compatibility
address generation, LAM, HLAT, EPT/NPT, memory encryption bits and
extensions that reinterpret reserved or ignored fields are outside
scope. There is no byte serializer or inverse choosing software bits.

The [entry cases][checks] exercise reserved fields, ignored bits and
the physical limit. The [walk cases][walk-checks] cover all three sizes
in both modes, distinct high-half frames, noncanonical input, all three
failures, inherited restrictions, PAT and A/D. They also prove
`WellFormed` for a total snapshot with a shared table. Run the
following at the repository root with its pinned toolchain.

```sh
lake build --wfail +Silmaril.Machine.X86.Paging.Codec.Checks +Silmaril.Machine.X86.Paging.Walk.Checks
lake env leanchecker --fresh Silmaril.Machine.X86.Paging.Codec.Checks
lake env leanchecker --fresh Silmaril.Machine.X86.Paging.Walk.Checks
```

[virt]: ../../../../Silmaril/Machine/VirtualAddress/Defs.lean
[linear]: ../../../../Silmaril/Machine/X86/Paging/Linear/Defs.lean
[linear-laws]: ../../../../Silmaril/Machine/X86/Paging/Linear/Thms.lean
[tree]: ../../../../Silmaril/Machine/X86/Paging/Tree/Defs.lean
[tree-laws]: ../../../../Silmaril/Machine/X86/Paging/Tree/Thms.lean
[walk]: ../../../../Silmaril/Machine/X86/Paging/Walk/Defs.lean
[walk-laws]: ../../../../Silmaril/Machine/X86/Paging/Walk/Thms.lean
[walk-checks]: ../../../../Silmaril/Machine/X86/Paging/Walk/Checks.lean
[access]: ../../../../Silmaril/Machine/X86/Paging/Access/Defs.lean
[access-laws]: ../../../../Silmaril/Machine/X86/Paging/Access/Thms.lean
[sdm]: https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html
[defs]: ../../../../Silmaril/Machine/X86/Paging/Defs.lean
[thms]: ../../../../Silmaril/Machine/X86/Paging/Thms.lean
[codec]: ../../../../Silmaril/Machine/X86/Paging/Codec/Defs.lean
[codec-laws]: ../../../../Silmaril/Machine/X86/Paging/Codec/Thms.lean
[checks]: ../../../../Silmaril/Machine/X86/Paging/Codec/Checks.lean
