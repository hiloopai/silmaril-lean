module

import Silmaril.X86.ABI
import Silmaril.X86.ABI.Examples
meta import Silmaril.X86.ABI.SysV.Examples.Defs
import Silmaril.X86.Registers.Fragment.Thms
meta import Silmaril.X86.ABI.Bridge.Linux.Thms
meta import Silmaril.X86.ABI.Bridge.SysV.Defs

/-! Call-boundary observations through the public ABI and architecture-fragment APIs. -/

namespace Silmaril.X86.ABI.Linux.Bridge.Examples

open Silmaril.Machine.ArchFragment (SimplyRepresented TotalParse TotalRepr PartialParse)
open Registers (selected)

/-- Linux read(3, 100, 5) with nonzero high bits of RAX, RDI and an unused R9. -/
def raw : RawEntry := ⟨0x100000000, fun i => [0x100000003, 100, 5, 0, 0, 99][i.val]?.getD 0⟩
def before := install .syscall raw (EntryState.blankCore 0)
def after := before.write .rax 2
def args := decode Native.read raw
def answer : ReturnValue Native.read := ⟨2, rfl⟩
def regs : Packet .syscall := selected (packet_core .syscall) (Registers.WithExtra.mk before 17)

example : TotalParse.parse regs = raw := observe_install _ _ _
example : TotalRepr.repr raw = regs := rfl
example (e : Entry) (rs : Packet e) :
    TotalRepr.repr (TotalParse.parse rs : RawEntry) = rs :=
  Silmaril.Machine.ArchFragment.repr_parse rs

example : (onSelections .syscall).Relates Native.read regs args (selected result_core after) answer := by
  apply (selections_iff Native.read before after args answer).mpr
  refine ⟨{}, (Contract.bare_pre_iff _ _ _ _).mpr ⟨by decide +kernel, ?_⟩, rfl⟩
  exact congrArg (decode Native.read) (observe_install .syscall raw _)

example : encode args ≠ raw := by
  intro h
  have hx := congrArg RawEntry.rax h
  exact (by decide : (encode args).rax ≠ raw.rax) hx

def fd (rs : Packet Native.read.mode.entry) : Option Nat :=
  (PartialParse.parse? rs : Option (Arguments Native.read)).map fun x => (x.get 0).toNat

#guard fd regs == some 3
#guard fd (pack .syscall (encode args)) == some 3
#guard (unpack .syscall regs).slots 5 == 99
#guard (encode args).slots 5 == 0
#guard (encode args).rax != raw.rax
#guard fd (pack .syscall { raw with rax := 1 }) == none

def compatReply (st : State) : Option Nat :=
  (PartialParse.parse? (selected result_core st) : Option (ReturnValue I386.read)).map
    (fun r => r.raw.toNat)

#guard compatReply (after.write .rax 0x100000002) == some 2

end Silmaril.X86.ABI.Linux.Bridge.Examples

namespace Silmaril.X86.ABI.SysV.Bridge.Examples

open SysV.Contract (width slices)
open Silmaril.Machine.ArchFragment (SimplyRepresented)

def sig : Contract.Fixed := ⟨{ named := [.vector 16], result := none }, rfl⟩
def bits := 0x12340000000000005678#128
def args : Arguments sig.val := ⟨(bits, ()), ()⟩
def policy : Contract.Policy := ⟨fun _ _ => True, fun _ => False⟩
def ctx : Contract.Context := ⟨4096, 8192, 1016, none⟩
def query := (Contract.fixed policy).inputs sig ctx args ⟨.named ⟨0, by decide⟩, .read, .value⟩
def parts : List Range := [⟨0, 8, .register (.vector 0 0)⟩, ⟨8, 8, .register (.vector 0 8)⟩]
def upper : RegRange width := ⟨.vector 0, ⟨64, 64, by decide⟩⟩

#guard query == slices parts
#guard bank.selection query (.zmm 0) && !(bank.selection query (.zmm 1))

def state : Contract.State where
  machine := ⟨(EntryState.blankCore ctx.entry).write .rsp ctx.sp, ⟨[], ∅⟩⟩
  vectors := fun _ => bits.setWidth 512
  x87 := fun _ => 0
  direction := false
  x87Mode := true
  mxcsr := 0
  x87Control := 0
  fsBase := 0

def image := storage (.vector 16) parts state

#guard parts.map image.read == [some 0x5678, some 0x1234]
#guard (readArguments sig.val (ctx.call state) (tagsOf _ args.named) (tagsOf _ args.extras)).map
  (fun a => (a.named.1 : BitVec 128).toNat) == some bits.toNat

example (st : Contract.State) :
    SimplyRepresented.Rel (Ty := (Ty.vector 16).Value) bits (storage (.vector 16) parts st) ↔
      Encodes (.vector 16) bits (gather (readState st) parts) :=
  related_iff st (.vector 16) parts (by decide) bits

/-- The same SSEUP slice on the architecture fragment's physical ZMM0 cell. -/
example (s : Features.State) :
    bank.slice upper (Registers.selected pool_features s) (by decide) =
      (Silmaril.Machine.ArchFragment.X86.fields.get s (.zmm 0)).extractLsb' 64 64 := rfl

end Silmaril.X86.ABI.SysV.Bridge.Examples

namespace Silmaril.X86.ABI.SysV.Bridge

open SysV.Examples.WriteOnly

/-- Exercise the actual indirect-result plan, including the backing on a
mapping that has write permission alone. -/
def checkOutput : Option Bool := do
  let final ← produce invocation
  let plan ← (signature.atCall invocation).toOption
  let rs ← (plan.resultRanges invocation.resultStorage).toOption
  let input := storage triple rs final
  let output := outputStorage triple rs final
  let image ← gather output.read rs
  let value ← triple.shape.decode (triple.shape.tagsOf answer.value) image
  return (gather input.read rs).isNone &&
    ((value.1.toNat, value.2.1.toNat, value.2.2.1.toNat) == (12, 34, 56))

#guard checkOutput == some true

end Silmaril.X86.ABI.SysV.Bridge
