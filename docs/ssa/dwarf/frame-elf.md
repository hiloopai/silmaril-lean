# ELF exception frames and whole-function validation

Linux x86-64 GCC and Clang can emit unwind instructions in `.eh_frame`.
Its record headers, pointer encodings and register defaults belong to the
ABI. Use [Frame](frame.md) for DWARF 4/5 `.debug_frame`. The two readers
share the CFI instruction grammar, row compiler, expression checks and
caller recovery rules. Neither tries the other reader on failure.

## Choose the evidence

* For an existing trace, supply the call and the instruction intervals to
  [Eh.validateRange](../../../Silmaril/Dwarf/Frame/Range/Defs.lean).
  Its outer result reports section errors. Its inner result reports an
  extent, coverage or unwind error. For repeated queries, use
  `Eh.decode` once and call `s.checkRange site stop states (scalarEvaluator .little)`.
* For a straight-line leaf, use [Leaf.validate](../../../Silmaril/Dwarf/Frame/Leaf/Defs.lean)
  starting **before the call**. The model supplies a single step with its
  decoded byte length, RIP, RSP, preserved columns and a machine projection.
  The checker derives the caller from the model. Supply the callee's symbol
  bounds independently of the unwind table.

```lean
import Silmaril.Dwarf.Frame.Defs
open Silmaril.Dwarf.Frame

def checkLeaf {σ : Type} (m : Leaf.Model σ) (caller : σ)
    (src : Eh.Source) (entry size : Nat) : Except Leaf.Fault Unit :=
  Leaf.validate m src caller entry (entry + size) 64
```

The step budget counts callee instructions including RET. The call successor
must start at the specified entry. The pre-call RSP gives the expected CFA.
Column 16 must recover the address immediately following the call. The
post-return PC, RSP and preserved registers must also match the caller.
The model determines which additional registers are compared.

## File and address coordinates

[Eh.Source](../../../Silmaril/Dwarf/Frame/Eh/Defs.lean) carries the entire file,
the section's file offset and size, its virtual address at the chosen load
bias, and a `resolved` flag. The bytes are exactly the half-open file slice
`[offset, offset + size)`. Diagnostics and CIE links use offsets within
this slice. For a PC field at section offset `k`, the base is `address + k`.
The file offset never enters that sum.

The reader checks file and 64-bit virtual bounds. A false relocation flag
fails before parsing. A true flag **asserts** that the bytes already reflect
all required relocations. The library does not discover sections, apply
relocations, authenticate the file, check ELF load segments or establish that
the supplied address is where the section is mapped. Use a consistent
address space for the section, code, symbols and observations.

## Accepted ABI profile

See the [LSB 5.0 Core Generic pointer encodings, §10.5](https://refspecs.linuxfoundation.org/LSB_5.0.0/LSB-Core-generic/LSB-Core-generic/dwarfext.html),
[exception frames, §10.6.1](https://refspecs.linuxfoundation.org/LSB_5.0.0/LSB-Core-generic/LSB-Core-generic/ehframechpt.html)
and [SysV AMD64 psABI](https://gitlab.com/x86-psABIs/x86-64-ABI) §§3.2.1 and 3.6.2.

| Field | Accepted interpretation |
| --- | --- |
| Section | Uncompressed, little-endian, four-byte-aligned virtual base. Four-byte record lengths below 0xfffffff0 and divisible by four. A final four-byte zero length is optional. No bytes can follow it. |
| CIE | Zero ID. Exact canonical version 1 prefix with augmentation `zR`, code factor 1, data factor −8, RIP column 16, augmentation length 1 and encoding 0x1b. |
| CIE link | Positive distance from the FDE identifier field to the beginning of one earlier CIE. Reject self references, underflow and interior targets. |
| PC begin | `DW_EH_PE_pcrel` combined with `DW_EH_PE_sdata4`. Add the signed 32-bit displacement to the virtual address of its first byte. Reject a zero encoding, zero target or overflow. |
| PC range | Positive signed 32-bit byte count with no relative base. The exclusive end may equal 2⁶⁴. FDE augmentation length must be one zero byte. |
| Rules | Seed RBX, RBP and R12–R15 with `sameValue` before the CIE edits. Explicit rules override these defaults. CFA and RIP need explicit rules. |

The defaults are a policy for checking SysV preserved registers. They are
absent from the standard reader. The four-byte alignment check does not
certify stronger alignment requirements. Every record must belong to the
profile, including unreferenced CIEs. Empty catalogs cannot validate a range.

Other versions, noncanonical header encodings, extended lengths, other pointer
formats, indirect pointers, personality routines, LSDA, signal frames and
`.eh_frame_hdr` lookup are outside this profile. `DW_CFA_set_loc` needs
ABI-specific operand handling and is rejected. Vendor opcodes fail. The
[scalar expression limits](frame.md#scalar-expressions) still apply.
This reader does not implement exception dispatch or certify ABI conformance.

## What a successful check establishes

* [Eh.decode_sound](../../../Silmaril/Dwarf/Frame/Eh/Thms.lean) gives
  `Source.Describes`. Independent field relations account for every record
  in order through the slice boundary. Both inventories match the scan.
  Each FDE links uniquely and compiles to its stored rows. The CFI programs
  satisfy the [independent instruction grammar](frame.md#independent-header-and-instruction-encodings).
  `relative_iff` characterizes both signs by an integer in the signed
  32-bit interval with the given bit pattern.
* [DebugFrame.checkRange_iff](../../../Silmaril/Dwarf/Frame/Range/Thms.lean)
  requires one exact FDE extent and contiguous, nonempty intervals. For
  every byte, the original program of the unique covering FDE recovers the
  expected caller. `CorrectRange.at_pc` supplies the covering observation.
  `Eh.validateRange_sound` combines this result with the file evidence.
* [Leaf.validate_sound and Correct.throughout](../../../Silmaril/Dwarf/Frame/Leaf/Thms.lean)
  connect the same linked catalog and call to a chain of model steps through
  return. Each checked byte belongs to an instruction with a reachable
  pre-state. Interior bytes use that same state. They are never executed as
  additional instructions.

The checker visits every byte and scans descriptions and rows at each query.
It is intended for short functions. It rejects gaps, overlaps, ambiguity,
shortened traces, nested calls, nonsequential successors and budget exhaustion.
The theorem is relative to the supplied model and its register projection.
It gives no guarantee for other paths, inputs or hardware implementations.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Frame.Eh.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Frame.Eh.Tests
```

The [synthetic tests](../../../Silmaril/Dwarf/Frame/Eh/Tests.lean) include
a wrong CFA for just one interior byte. Kernel examples cover signed bounds
and complete range recovery. Executable guards exercise malformed file bytes.
The [Frame audit](frame.md#reproduce) covers all three new APIs and their proofs.

On Linux x86-64 with GCC, Clang, GNU readelf, nm and Python 3, run the
[opt-in compiler harness](../../../tests/dwarf/frame_elf_compilers.py).

```sh
lake build --wfail +Silmaril.Dwarf.Frame.Leaf.Defs +Silmaril.X86.EntryState +Silmaril.X86.Ext.Machine
lake env python3 tests/dwarf/frame_elf_compilers.py
```

It builds its own leaf and caller with no startup files, libraries or PIE.
It requires ELF64 little-endian x86-64 ET_EXEC with no relocations or dynamic
section. GNU readelf and nm supply section and symbol coordinates. The
[Lean client](../../../tests/dwarf/FrameElfCompiler.lean) installs the same
file's text as read-only executable memory, a separate initially unbacked
writable stack and distinct initial register values. It uses the public
[x86 fetch and step model](../../../Silmaril/X86/Ext/Machine.lean) to execute
the direct call, every callee instruction and the return. It reads saved
words only from the resulting memory and checks all six preserved GPRs.
The harness never executes the linked file on the host.

The matrix uses both compilers at `-O0` and `-O2`, with and without frame
pointers. Each run also tries a shorter symbol, a shifted section address
and insufficient step budget. These are executable tests on fresh files.
The generic theorems are kernel-checked. The external ELF coordinates and
each concrete compiler run are not kernel certificates.
