# Typed x86 register observations

Import [`Silmaril.X86.Registers`](../../../Silmaril/X86/Registers.lean) for
names, sets, the base-state adapter and generic codecs. This module is
independent of CPUID. The additional adapters have separate imports.

| Module under `Silmaril.X86.Registers` | Use |
| --- | --- |
| [`ABI.Thms`](../../../Silmaril/X86/Registers/ABI/Thms.lean) | Integer argument, return and callee-saved sets from an existing calling convention |
| [`Fragment.Thms`](../../../Silmaril/X86/Registers/Fragment/Thms.lean) | Extended user state and the architecture fragment's typed storage |
| [`Write.Thms`](../../../Silmaril/X86/Registers/Write/Thms.lean) | Integer destination updates in 64-bit mode |

## Reading a subset

A `RegisterSet` is a predicate `Register → Bool`. A value of
`Silmaril.X86.Registers S` takes a name **and a proof of membership in S**
and returns a `BitVec` of that name's width. A file of any type F can
implement S by supplying this observation for each state. For example,
a caller can read EAX on a richer carrier without naming its extra fields.

```lean
module

public import Silmaril.X86.Registers

open Silmaril.X86
open Silmaril.X86.Registers

def eaxOnly := RegisterSet.names [.eax]

theorem eax_core : eaxOnly.subset RegisterSet.core :=
  RegisterSet.names_subset (by decide)

example (s : State) (extra : Nat) :
    selected eax_core (WithExtra.mk s extra) ⟨.eax, by decide⟩ =
      (s.read .rax).setWidth 32 := rfl
```

Use `read S f` for an implemented set, `selected h f` for a proved subset,
or install `Machine.ArchFragment.Implements.restrict h` as a local instance.
The inclusion proof identifies which larger view to use. Restrictions
compose. `Implements.via` lifts a view along a projection. `CompleteFile`
provides every subset of **its own key space**.

`union`, `inter` and `diff` operate on sets. `merge` and `supplement` combine
a view with explicitly supplied observations. Shared names retain the
original values. `merge_right` recovers the added view under agreement on
the overlap. The [tests](../../../Silmaril/X86/Registers/Tests.lean) include
a file carrying both a machine state and external segment selectors.

## Names, storage and availability

The [name table](../../../Silmaril/X86/Registers/Defs.lean) follows the
[OSDev register families, revision 30266](https://wiki.osdev.org/index.php?title=CPU_Registers_x86-64&oldid=30266).
The sixteen GPRs use the existing `X86.Reg` in hardware order. For
example, `.eax` abbreviates `.gpr (.d .rax)`. These names are views.

| Family | Named sets and interpretation |
| --- | --- |
| Integer | `gpr`, `gpr64`, `gpr32`, `gpr16`, `gpr8`, including the four high bytes |
| Instruction pointer | `pointers` contains RIP, EIP and IP. Stack, frame and index registers belong to `gpr`. |
| System | `segments` (16-bit selectors), `flags`, `controls`, `debug`, `protectedMode` (80-bit GDTR/IDTR, 16-bit LDTR/TR selectors) |
| Model-specific | `msrs` indexed by 32-bit address, including EFER, FS.base, GS.base and KernelGSBase |
| Historical | `legacyTest` names TR3–TR7 for classification only |
| Extended | `simd`, `xmm`, `ymm`, `zmm`, `masks`, `mmx`, `x87`, and the name `.mxcsr` |

Reserved control encodings and DR4/DR5 aliases have no independent cells
here. `all` ranges over the vocabulary. It makes no claim about the
existence of every MSR, historical register or optional extension.

* `X86.State` implements `core` through its GPR bank, RIP and FS base.
  Its six optional arithmetic flags cannot supply a full FLAGS word.
  The FS selector and other system state require separate evidence.
* `Features.State` implements the same core and `features`, which also
  exposes the modeled vector, opmask, MXCSR and x87 cells. It supplies
  a complete file for the smaller physical key space of
  [`ArchFragment.X86.schema`](../../../Silmaril/Machine/ArchFragment/X86/Defs.lean).
  `footprintEquiv` reuses the schema's equivalence between local footprints
  and typed observations. `selected_core` proves agreement of the two views.

An arbitrary observation can assign inconsistent values to two aliases.
Realizability is a separate condition. The adapters derive overlapping
views from shared storage. No adapter invents cells for missing state.

## Writes and aliasing

`GprView.write` describes an already decoded integer destination. A
32-bit write zero-extends, a 16-bit or low-byte write merges with the
upper bits, and a high-byte write replaces bits 15–8 only. The API proves
read-back, preservation of other GPRs, flags, RIP and FS.base, and
agreement with the local machine's narrow writes. AH, CH, DH and BH are
unavailable with a REX prefix. Decoding determines which names are legal.

XMM/YMM observe the low 128/256 bits of ZMM. Write behavior depends on
the instruction and encoding. The existing feature machine distinguishes
`writeXmmLegacy`, `writeXmmVex` and `writeYmmVex`. The observation layer
provides no unconditional vector write. MMX reads the low 64 bits of a
physical x87 slot. ST(i) indexes through TOP. `mm_st_alias` relates the
two views. The full x87 control, status and tag words are 16 bits each.
Reading stored bits does not establish instruction availability, valid
tags or freedom from exceptions.

The [Intel SDM, vol. 1](https://cdrdv2-public.intel.com/929351/253665-093-sdm-vol-1.pdf)
describes integer writes in §3.4.1.1 and MMX mapping in §§9.5 and 9.6.8.
See the [local feature state](../../../Silmaril/X86/Features/State.lean)
for vector updates and the x87 stack mapping.

## Representations and calling conventions

[`Machine.ArchFragment.Codec`](../../../Silmaril/Machine/ArchFragment/Codec.lean)
defines `Ty -|> Regs` as a relation. Each of `TotalRepr`, `PartialRepr`,
`TotalParse` and `PartialParse` independently characterizes its successful
results by that relation in both directions. The total capabilities supply
partial instances by returning `some`. For a decidable predicate P, the
subtype `{x // P x}` inherits representation and gets a checked partial
parser. `PartialRepr.guard` supplies a partial encoder on the original
domain for the strengthened relation.

`Bijection` derives the relation and all four capabilities from a Lean
equivalence. Use `Bijection.via` for a lossless higher-level interpretation
and `Bijection.on` for a change of observation type.
`Registers.tupleEquiv` in the generic namespace proves both directions
between an ordered heterogeneous tuple and the exact selection of its
distinct names. The [CPUID codecs](x86-cpuid.md) use all three operations.
The [indexed page instances](../../../Silmaril/X86/CPUID/Indexed/Defs.lean)
derive the four-register codec from the word inverses and the vendor
codec from the byte packing inverses. Neither choice changes the file
or the calling convention.

`intArgs`, `intReturns` and `calleeSaved` derive sets from the actual
`Machine.CallingConvention Reg` lists. The lists retain positional order.
`preserved_iff` identifies the convention's `Preserved` predicate with
equality of the selected callee-saved views. The [System V instance](../../../Silmaril/X86/CallingConvention.lean)
supplies the lists used in the examples. Stack discipline and other
calling-convention obligations are separate.

```sh
lake build --wfail +Silmaril.Machine.ArchFragment.Codec +Silmaril.X86.Registers +Silmaril.X86.Registers.Tests
```
