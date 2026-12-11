# Getting started with indexed x86 ABIs

Start with [`Silmaril.X86.ABI`](../../../Silmaril/X86/ABI.lean) for both
clients, the shared contract and the public laws. Use
[`Silmaril.X86.ABI.Defs`](../../../Silmaril/X86/ABI/Defs.lean) for the two
executable descriptions. The narrower imports below can be used independently.

| Task | Import under `Silmaril.X86.ABI` | Guide |
| --- | --- | --- |
| Define a contract or query locations | `Contract.Defs` | [Contracts and refinement](x86-abi-contract.md) |
| Connect a contract to machine state or checked memory | `Contract.Machine.Thms` | [Machine interpretation](x86-abi-contract.md#machine-interpretation-and-evidence) |
| Observe typed register slices or transport a contract through a codec | `Bridge.Thms` | [Register selections and client adapters](x86-abi-contract.md#read-a-typed-register-selection) |
| Decode a Linux call or inspect its memory operands | `Linux.Contract.Thms` | [Linux syscall data](x86-abi-linux.md) |
| Compute a System V type layout without a call | `SysV.Layout.Defs` | [LP64 types](x86-abi-sysv.md#types-and-representations) |
| Use a checked example of an indirect result in write-only memory | `Examples` | [System V fixture](../../../Silmaril/X86/ABI/SysV/Examples/Defs.lean) |
| Plan a fixed or variadic System V call | `SysV.Contract.Thms` | [System V AMD64 calls](x86-abi-sysv.md) |

## Ask where a value lives

Suppose a pointer has the value 100. Linux `read(fd, buf, 5)` identifies
the five bytes starting there as possible output. A System V signature
with one pointer argument identifies where the pointer is passed but
leaves its target unspecified. Try the
[checked example](../../../Silmaril/X86/ABI/Examples.lean).

```lean
module

import Silmaril.X86.ABI
meta import Silmaril.X86.ABI.Defs

open Silmaril.X86.ABI

def buffer : ByteRange := ⟨100, 5, by decide⟩

namespace ReadExample

def args : Linux.Arguments Linux.Native.read :=
  Linux.decode Linux.Native.read ⟨0, fun i => [3, 100, 5][i.val]?.getD 0⟩

def capacity := Linux.Contract.bare.inputs Linux.Native.read {} args
  ⟨.operand 1, .write, .pointee⟩

#guard capacity.overlapsMem buffer == some true

end ReadExample

namespace PointerExample

def sig : SysV.Contract.Fixed := ⟨{ named := [.pointer], result := none }, rfl⟩
def args : SysV.Arguments sig.val := ⟨(100#64, ()), ()⟩
def policy : SysV.Contract.Policy := ⟨fun _ _ => True, fun _ => False⟩
def ctx : SysV.Contract.Context := ⟨0x1000, 0x2000, 1016, none⟩
def location (role : Role) := (SysV.Contract.fixed policy).inputs sig ctx args
  ⟨.named ⟨0, by decide⟩, .read, role⟩

#guard (location .address).registers.known.map (fun r => r.reg) == [.gp .rdi]
#guard (location .address).overlapsMem buffer == some false
#guard (location .pointee).overlapsMem buffer == none

end PointerExample
```

The address in the second call occupies RDI, so its storage has no memory
overlap (`some false`). A spilled address would occupy stack bytes. Neither
placement resolves access to the pointee (`none`). The example policy adds
no alias restrictions and allows no additional writes. Supply your own
policy when proving properties of a concrete function.

Use `inputs` before a result exists and `outputs` with the same context
and arguments on return. Direction is from the kernel's or callee's
perspective. A write query at entry can describe a capacity. Inspect
`registers.known` for bit ranges and `memory.known` for byte ranges.
Each has its own `complete` flag. An incomplete answer can still contain
useful ranges. Completeness is relative to the logical query. It does
not certify that an access occurred, bound every access during execution
or guarantee preservation of unlisted locations.

## From locations to a relation

Choose an index `i` and a contract `c`. Prove `c.Holds i before ctx args
after result` to check entry and return using the same context. Use
`c.Relates` to hide the context or `c.Step` to hide the data as well.

* Linux supports native SYSCALL, i386 INT 0x80 and x32 SYSCALL at
  [v6.18](x86-abi-linux.md#coverage-at-v618). Use `Linux.dispatch` to
  select a signature by EAX and retain unknown packets, or
  `Linux.dispatchWith` for the memory tree. `Linux.Contract.bare` and
  `full` give the corresponding indexed relations. Inspect the tree's
  issues for unresolved layouts, effects or unavailable data.
  The [optional frame](x86-abi-linux.md#opt-in-byte-preservation)
  requires independent evidence of preservation outside all modeled
  writes. Hiding both trees in `full.Step` leaves only the register
  constraint.
* System V uses `SysV.Signature` and the independent `SysV.Ty` language.
  Choose `SysV.Contract.fixed` or `variadic`. The latter indexes the
  extra arguments by their promoted types. The
  [traversal laws](x86-abi-sysv.md#evidence-and-scope) require explicit
  assumptions about the saved registers, stack bounds and union choices.

These contracts describe observable data. They do not verify Linux or a
compiler implementation. See the individual guides for source revisions,
coverage, assumptions and examples with concrete states.

## Run the checks

From the repository root, with the [pinned Lean toolchain](../../../lean-toolchain),
run the focused suite and layout check.

```sh
make x86-abi-check
scripts/check-layout.sh
```

The [Make target](../../../Makefile) builds the public import and all Lake
examples with `--wfail`, audits the transitive axioms and runs both Linux
regressions. On Linux x86-64 it runs a C11 System V probe with `CC`, then
repeats it with `-mavx512f` if the host advertises AVX-512F. Other hosts
still run the Lean checks. The suite is also selected by `make check`
for the library and scoped ABI changes. Regenerating the Linux catalogue
is a [separate check](x86-abi-linux.md#reproduction-and-sources) that
requires the pinned kernel archive.
