# System V AMD64 calls on LP64

Import [SysV.Defs](../../../Silmaril/X86/ABI/SysV/Defs.lean) for executable operations
or [SysV.Thms](../../../Silmaril/X86/ABI/SysV/Thms.lean) for the public proof interface.
The namespace is `Silmaril.X86.ABI.SysV`. The model covers prototyped fixed
and variadic calls. An entry contract determines the explicit argument values
up to application-supplied union choices. Under the save-area and address
hypotheses in `entry_reads`, the callee's executable traversal recovers every
promoted extra and ends at the caller's predicted cursor.

## A mixed argument

```lean
import Silmaril.X86.ABI.SysV.Defs

open Silmaril.X86.ABI.SysV

def pairType : Ty := .struct [.double, .int]
def sig : Signature :=
  { named := [.pointer], result := some pairType, mode := .variadic [pairType] }
def pairValue : pairType.Value := (BitVec.ofNat 64 0x4000000000000000, BitVec.ofNat 32 37, ())
def args : Arguments sig := ⟨(BitVec.ofNat 64 0xdead, ()), (pairValue, ())⟩
def answer : ReturnValue sig := ⟨pairValue⟩
```

`args.ranges` assigns the pointer to RDI, the double to XMM0 and the
integer to RSI. The integer's eightbyte mask is `0xffffffff`.
`answer.ranges` uses XMM0 and RAX. With save base 4096,
`vaRanges` reports eight bytes at 4144 followed by eight at 4104, in
object order. The [executable example](../../../Silmaril/X86/ABI/SysV/Examples/Thms.lean)
reads these slices with nonzero padding and advances the GP/FP offsets from
8/48 to 16/64. The address 0xdead can remain unmapped.

## Types and representations

[Layout.Defs](../../../Silmaril/X86/ABI/SysV/Layout/Defs.lean) works independently
of a signature, memory, tag lookup or machine execution. `Ty.layout` returns
size and alignment in bytes, cleaned classes, immediate member offsets in
bits, a value shape and a `ClassTree` for enclosing aggregates. The tree
retains the grouping and relative offset of each child. A layout error
precludes planning.

| Object | Value and layout |
| --- | --- |
| Boolean, signed/unsigned integers through `__int128`, `_BitInt(N)` | Bool or precision-sized bit vector. Signed values use two's-complement bits. Above 64 bits, bit-precise integers use 8-byte chunks and alignment 8. `__int128` has alignment 16. |
| Data and function pointers | 64-bit address. Null is zero. No pointee or implicit memory access. |
| Binary16, bfloat16, binary32/64/128, decimal32/64/128, x87 | Format bits. Select x87 or binary128 explicitly for the target's `long double`. An x87 component has 80 meaningful bits in 16 bytes. |
| Vectors and complex | Vectors of 8/16/32/64 bytes. Complex binary16/32/64/128 or x87 in real, imaginary order. |
| Arrays, structs and unions | Finite indexed elements, nested products and nested sums respectively. `Ty.variableAlignment` includes the special alignment of standalone arrays and VLAs. Element stride and member alignment use the object layout. |
| Bit-fields | Explicit signedness, integral storage unit up to 64 bits, width and visibility. Low bits first, shared units, unnamed holes and zero-width barriers. Unnamed fields do not raise record alignment. |

Natural records round up to their most restrictive alignment. `RecordStyle`
also supports power-of-two over-alignment and GNU-style packing. Packed
nonzero bit-fields may cross unit boundaries. Unaligned primitive fields other than bit-fields
force MEMORY. Unions overlay their members at zero and classify all arms.
The value selects just one arm. The terminal product is Unit and the
terminal sum is Empty.

Class merging is order-sensitive across group boundaries. For instance,
in a union of long double and `struct { float a; int b; long c; }`,
the record's first eightbyte becomes INTEGER before meeting X87.
Both union orders return in RAX/RDX. Flattening the float into the
outer union could merge SSE with X87 prematurely and force MEMORY.

`ClassTree.place` checks alignment at the cumulative position, classifies
each child on the enclosing eightbyte grid, and passes its cleaned classes
to the parent. A packed `struct { char c; int i; }` spills on its own.
After three leading bytes the integer lands at byte four, and the whole
eight-byte parent fits one GP register. The child's standalone MEMORY
classification cannot be reused there. `group_grid` proves that rebasing
to a grid boundary preserves each member's absolute position.
`group_at_origin` relates recursive classification at zero to the
standalone group layout.

Natural psABI layout places a record member at its required alignment.
Under the GNU packed extension, a displaced group is classified using
its primitive field offsets. For example, a child containing just
`unsigned i : 1` has size and alignment four. After a char in a packed
parent, its bit-field starts at bit eight. The parent has size five,
alignment one and one INTEGER class. An ordinary unsigned int there
would force MEMORY. This packed layout is compiler-specific.

`Shape.encode` produces a mask and payload. `Pattern.canonical` clears
unspecified bits. `Shape.Represents` requires coverage of the mask, agreement
on those bits and agreement of each constituent with the image.
`Shape.decode` takes the union choices separately. No discriminant is
invented in memory. Padding, high bits outside an integer's representation,
unused bits of a bit-precise integer and unused vector lanes remain free.
All eight low bits of a Boolean must represent 0 or 1. `decode_sound` and
`decode_complete` relate projection and the representation predicate.

## Planning and observing a call

[Plan.Defs](../../../Silmaril/X86/ABI/SysV/Plan/Defs.lean) reuses the native
[merge, cleanup, aggregate, chunks and planReturn](../../../Silmaril/Machine/SystemV/Abi/Defs.lean)
and the [integer convention](../../../Silmaril/X86/CallingConvention.lean).
It exposes the allocation cursor between arguments. Both register demands
are checked before either bank advances. SSEUP continues in the previous
vector register. x87 arguments spill, while x87 results use ST0 and, for
complex x87, ST1. Direct mixed results use independent GP and vector
indices. MEMORY results reserve RDI before all explicit arguments.

| Query | Meaning |
| --- | --- |
| `s.plan`, `s.plan base`, `s.atCall call` | Stack offsets relative to zero, absolute addresses at pre-CALL RSP, or addresses at entry RSP + 8. |
| `p.argumentRanges`, `p.controlRanges sp` | Explicit arguments in source order, then separately the stack pointer, return link, optional AL and hidden RDI. |
| `p.resultRanges storage`, `p.echoRanges` | Result slices and separate RAX echo for indirect returns. |
| `args.ranges base`, `answer.ranges storage` | Each value slice paired with its significance mask and canonical bits. |
| `readArguments`, `readReturn` | Partial typed readers. They check the value representation, including the return echo, without checking every control or ownership obligation. |

A `Range` gives the byte offset in the object, byte count and either an
absolute memory start or a native register location. A vector location
includes its byte offset. Memory intervals are half-open. The queried
storage may include padding. `gather` scatters observations into the
original object positions and tracks which bits were supplied.

[Call.Defs](../../../Silmaril/X86/ABI/SysV/Call/Defs.lean) uses
[the native FFI state, return and frame](../../../Silmaril/Machine/SystemV/Abi/Ffi/Defs.lean)
over x86 machine state and `Process.Memory`. `Precondition` requires a
successful plan, RIP, return link, stack alignment and bounds, arguments,
direction flag, x87 mode, consistent FS base and applicable AL. Indirect
storage must be writable, aligned, in bounds and disjoint from the link and
spilled arguments. The backing bytes may be absent on entry. The caller supplies an additional predicate for other
visible aliases. Pointer targets are outside the ABI observation even when
the pointer itself spills.

`Postcondition` checks the result, return RIP, restored RSP after RET,
preserved GPRs, FS base, MXCSR control bits, x87 control word, x87 mode and
clear direction flag. `mayClobber` queries GP, vector and x87 data registers.
`Ffi.Frame` preserves mappings and bytes outside indirect storage and the
client's write footprint. By default, `unrestrictedWrites` leaves every
body write unspecified, including writes through pointer arguments.
`unrestricted_frame` shows that only the region map (including permissions)
must stay fixed in this default frame. When choosing a smaller footprint,
include any permitted stack scratch, red-zone use or application writes. The psABI's 128-byte red zone
does not grant a function arbitrary writes to caller memory.

Input observations use read permission. For an indirect return,
`observeOutput` examines the final backing bytes using the same write
permission as the entry check. This is a specification observation and
performs no callee load. `observeOutput_written` proves recovery after
`Process.Memory.writeBytes` without requiring read permission or prior
backing. `readReturn` uses this observation and still checks the RAX echo.

The [write-only fixture](../../../Silmaril/X86/ABI/SysV/Examples/Defs.lean)
has no explicit arguments. The link at RSP 4088 is readable. RDI is
8192, the base of a disjoint write-only 24-byte buffer without initial
backing. `Examples.WriteOnly.realizes` proves that every admitted entry
for this signature can produce the three longs 12, 34 and 56 via
`writeBytes` and a return-state update. `Examples.WriteOnly.fixture`
proves the concrete entry, successful production, the full postcondition
with an empty body-write footprint, denial of ordinary result-buffer
reads and recovery of the typed result. This is a witness at the call
boundary, without an instruction-execution claim.

## Variadic calls

[Varargs.Defs](../../../Silmaril/X86/ABI/SysV/Varargs/Defs.lean) uses the native
`VaList.next` byte-offset algorithm. The signature separates named formals
from a list of promoted actual types. This list indexes the verification
and traversal APIs. It is absent from the physical cursor.
`plan_prefix` proves that planning only the named prefix yields the same
initial cursor, including hidden RDI and named stack arguments. The
overflow pointer excludes high-address frame padding.

* `Ty.parameter` adjusts outer array parameters to pointers.
  `Ty.promote` also maps Boolean, char and short to signed int on LP64
  and ordinary float to double. It does not descend into records, complex
  values or other aggregates. Bit-precise integers and extended floating
  formats retain their types. `extra_promoted` proves that the planner
  accepts only fixed points of the promotion operation. Supply the
  **converted values** in `Arguments.extras`.
* Named wide vectors may use YMM/ZMM with the matching profile. Unnamed
  wide vector-class objects spill. AL bounds the total number of vector
  registers used, including named ones, from above and is at most 8.
  The other bits of RAX are free. `Cursor.saveRanges` queries candidate
  register reads and memory writes from the named cursor and AL.
* `vaListType` is a one-element array of a 24-byte, 8-aligned record.
  GP/FP offsets at bytes 0/4 are unsigned 32-bit integers. Overflow/save
  pointers at bytes 8/16 are 64-bit addresses. `vaRecordRange`, `vaRecord`,
  `VaStored`, `vaLoad` and `vaStore` expose its memory representation.
* GP slots occupy bytes [0,48) in steps of 8. XMM slots occupy [48,176)
  in steps of 16. Only needed slots require initialized bytes.
  `vaStart`, `vaLocate`, `vaRanges` and `vaArg` initialize, advance,
  query and fetch. A mixed value or two-register integer is reconstructed
  without assuming contiguous or suitably aligned save slots.
* `vaCopy` duplicates the cursor and shares its backing storage.
  `vaEnd` returns a dead handle. A dead handle cannot fetch or copy.
  Exhaustion and the next requested type are tracked by the remaining list.
  These are pure state transitions. C object lifetime, linear use of the
  updated handle and storage for distinct copies are client obligations.

## Shared ABI client

Import [SysV.Contract.Defs](../../../Silmaril/X86/ABI/SysV/Contract/Defs.lean) or
[SysV.Contract.Thms](../../../Silmaril/X86/ABI/SysV/Contract/Thms.lean) for the
client of [ABI.Contract](../../../Silmaril/X86/ABI/Contract/Defs.lean).
In the namespace `Silmaril.X86.ABI.SysV.Contract`, `sysv policy` is indexed
by `Signature`. `fixed policy` and `variadic policy` restrict the index
to the corresponding signature subtype. All three use the same
`Arguments`, `ReturnValue` and native FFI state.

`Context.ofCall` extracts the entry and exit PCs, entry RSP and optional
result storage. Both relations check RSP against the initial machine.
Supply the alias predicate in `Policy`. The optional `writes` field defaults
to `unrestrictedWrites`. Both
remain fixed when `ABI.Contract.Relates` hides the call context.

For inputs use the read direction, for outputs the write direction.
Other phase/direction combinations have no boundary effects. The
[client examples](../../../Silmaril/X86/ABI/SysV/Contract/Examples/Thms.lean)
exercise `inputs`, `outputs`, `locations` and overlap tests.

| Field | Role and storage |
| --- | --- |
| `.named i`, `.extra i` | Finite indices into the two type lists. Use `dataRole t` for the incoming object, including a spilled pointer itself. |
| `.result` | Outgoing object at `dataRole t`, in registers or indirect storage. |
| `.sret` | `.address` selects incoming RDI or outgoing RAX. Outgoing `.pointee` selects the result buffer. |
| `.al` | Incoming `.value` selects bits [0,8) of RAX in variadic mode. |
| `.stackPointer`, `.instructionPointer`, `.link` | `.address` selects RSP, RIP or the incoming eight-byte return link. |

`dataRole` is `.address` for an ordinary top-level pointer and `.value`
otherwise. For a whole-object `.pointee` query, `Ty.containsPointer`
inspects record members, array element types and every union arm.
It uses the declared type even for an empty array or an inactive arm.
If a pointer occurs, memory is unresolved and the register set is empty.
`target_overlap_unknown` rules out a negative overlap answer in that case.
This entails no load or permission to write. A pointer-free object has
an exact empty target footprint. The separate `.sret` field still identifies
the result buffer. Records are queried as whole by-value objects. Use the native layout and masked
slices for member offsets and padding. `vaLocations` reports the callee's
save-area or overflow reads separately from call-boundary inputs.

`Cell` names native GP, vector, x87 and RIP storage. Vector aliases
share one cell and differ by bit range. A failed bounds check preserves
other known slices and makes only the affected bank incomplete. An
absent result address leaves the RAX echo known. An invalid plan leaves
both banks unresolved. Queries describe storage and do not certify that
a call satisfies the precondition.

`holds_iff` and `relates_iff` give the native semantics with and without
an explicit call context. `named_encodes`, `extra_encodes` and
`result_encodes` connect the shared queries to the ordered native slices
that encode the indexed value. `memory_known` and `register_known`
characterize the converted intervals. `holds_frame` proves that the
queried hidden-result memory is complete and that all other changes are
confined to the policy footprint. `variadic_reads` recovers the extras
from the shared precondition with the same prologue and pointer bounds
as `entry_reads`.

## Evidence and scope

The [public theorems](../../../Silmaril/X86/ABI/SysV/Thms.lean) establish bank
limits, rollback, stack alignment, ordered nonoverlapping spills,
prefix independence and exact caller/callee agreement for one step and
arbitrary lists. `vaArg_ranges` connects the queried memory slices to the
relational value. `precondition_reads` and `postcondition_reads` recover
the indexed arguments and result. `entry_traversal` and `entry_reads`
connect entry to relational and executable traversal. The latter requires
the correct union choices, a representable save base and final overflow
pointer, and `SavedFor`. This sufficient prologue hypothesis equates just
the queried register slices and live stack slices before and after saving.
It can include padding within a slice.

These results concern the specified call boundary. They do not certify a
compiler, generated prologue, instruction trace, or all layouts against an
external implementation. Floating arithmetic, C expression conversions,
provenance, enum selection, C++ nontrivial object lowering, prototype-less
calls, x32, APX and AMX state are outside the model. Lower language-specific
types before planning. An array in a named signature is a by-value ABI
object unless the frontend applies parameter adjustment. The profile
rejects unsupported wide vector calls. The packed policy is an explicit
extension. Arbitrary compiler attributes and flexible array tails require
separate layout rules.

## Sources and discrepancies

* [AMD64 psABI, Low Level System Information](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/e1ce098331da5dbd66e1ffc74162380bcc213236/x86-64-ABI/low-level-sys-info.tex),
  §§3.1.2, 3.2 and 3.5.7, revision `e1ce098331da5dbd66e1ffc74162380bcc213236`.
  Source SHA-256 `2d42f2ab76b99a3b8456e6bc07e18314e85991119f72db90ca1175328e27b705`.
* [Upstream correction of the FP limit](https://gitlab.com/x86-psABIs/x86-64-ABI/-/commit/ab2062ad5653913c39124548943b1177330e34c8).
  The historical 304 assumed 16 vector argument registers. The current
  last slot is XMM7 at 160 and the exhausted offset is 176.
* Section 3.5.7 describes an exact count and its example table prints 3
  while showing four occupied vector registers and omitting the unnamed
  512-bit vector. We follow §3.2.3's explicit upper-bound rule. The
  `wide` regression uses four registers and stack offsets 0, 32 and 64.
  For stack traversal we use the actual required alignment, including
  32/64 and over-aligned records, following §3.2.2 and the wide-vector
  rule. The generic macro text only describes rounding to 16 above 8.
* [WG14 C23 draft N3096](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3096.pdf),
  integer promotions, function calls and variable arguments.

## Reproduce

Run these commands from the repository root with its pinned Lean toolchain and Lake manifest.

```sh
lake build --wfail Silmaril.X86.ABI.SysV.Defs Silmaril.X86.ABI.SysV.Thms Silmaril.X86.ABI.SysV.Examples.Thms
lake build --wfail Silmaril.X86.ABI.SysV.Contract.Defs Silmaril.X86.ABI.SysV.Contract.Thms Silmaril.X86.ABI.SysV.Contract.Examples.Thms
bash scripts/check-layout.sh
gcc -std=c11 -O0 -Wall -Wextra -Werror tests/x86/abi-sysv/crosscheck.c -o /tmp/sysv
/tmp/sysv
```

On a host supporting AVX-512F, repeat the GCC command with `-mavx512f`
and run the resulting binary. The [native probe](../../../tests/x86/abi-sysv/crosscheck.c)
passed with GCC 14.2.0 on x86-64, both with and without that option.
Disassembly of the wide call showed EAX set to 4. The probe checks both union orders, a nested union, realignment of a packed
child, a mixed child starting at byte four, materialized offsets, stack
advancement, copy independence and values. With one named int, the GP
offset advances from 8 to 24 after the record union, to 32 after a long,
and to 48 after the reversed union. The FP and overflow cursors stay put.
For fixed calls, disassembly showed `take_u(U, int)` receiving the union
in RDI/RSI and the integer in EDX. `make(int)` received EDI and returned
RAX/RDX. `echo_r(R)` used RDI and RAX. For the five-byte packed
bit-field parent, `get_bit` received RDI and ESI, `make_bit` returned
RAX, and `check_bit` advanced the GP offset from 8 to 16 without
moving the overflow cursor.
The Lean examples distinguish executable guards from kernel-checked examples.
