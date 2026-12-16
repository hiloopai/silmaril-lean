module

import Silmaril.Dwarf.Frame.Leaf.Defs
import Silmaril.X86.EntryState
import Silmaril.X86.Ext.Machine
meta import Silmaril.Dwarf.Frame.Leaf.Defs
meta import Silmaril.X86.EntryState
meta import Silmaril.X86.Ext.Machine

/-! # Derive every unwind observation by stepping freshly linked code -/

open Silmaril.Dwarf.Frame Silmaril.X86

namespace FrameElf

def pc (s : MState) : Nat := s.core.rip.toNat

/-- SysV DWARF columns differ from hardware register numbers. -/
def saved (s : MState) : List (Nat × Nat) :=
  ([(3, .rbx), (6, .rbp), (12, .r12), (13, .r13), (14, .r14), (15, .r15)] :
    List (Nat × Reg)).map fun (n, r) => (n, (s.core.read r).toNat)

def rsp (s : MState) : Nat := (s.core.read .rsp).toNat

def observe (s : MState) : Machine := {
  width := .w64
  reg := fun r => if r = 7 then some (rsp s) else (saved s).lookup r
  load := fun a => do
    let bs ← s.memory.readBytes a 8
    return (← wordOfBytes? bs).toNat }

/-- Fetch and execution both read the current machine memory. Only a
direct CALL, sequential retirements and a successful RET are admitted. -/
def model (exit : Word) : Leaf.Model MState := {
  pc, rsp, preserved := saved, observe
  step := fun s =>
    match Ext.fetch s.memory (pc s), Ext.step exit s with
    | .decoded (.call _) n, .retired t => some (.call n t)
    | .decoded .ret n, .returned t => some (.ret n t)
    | .decoded .ret _, _ => none
    | .decoded _ n, .retired t =>
      if pc t = pc s + n then some (.advance n t) else none
    | _, _ => none }

def run (file : ByteArray) (args : List Nat) : Except String Unit := do
  let [ehAddr, ehOff, ehSize, textAddr, textOff, textSize, call, start, size] := args
    | throw "expected section coordinates and symbol extents"
  let src : Eh.Source := ⟨file, ehOff, ehSize, ehAddr, true⟩
  let stop := start + size
  let sp := 0x80000000
  unless textOff + textSize ≤ file.size ∧ textAddr ≤ call ∧ call + 5 ≤ textAddr + textSize ∧
      textAddr ≤ start ∧ stop ≤ textAddr + textSize ∧ textAddr + textSize ≤ sp - 4096 do
    throw "invalid text or symbol extent"
  let text := (file.extract textOff (textOff + textSize)).data.toList.map UInt8.toBitVec
  let regs := fun (r : Reg) => BitVec.ofNat 64 (100 + r.toBitVec.toNat)
  let core := { EntryState.blankCore (BitVec.ofNat 64 call) with regs }
  let caller := EntryState.build (core.write .rsp (BitVec.ofNat 64 sp))
    [⟨⟨textAddr, textSize, ⟨true, false, true⟩⟩, some text⟩,
     ⟨⟨sp - 4096, 4096, ⟨true, true, false⟩⟩, none⟩]
  let .decoded (.call _) n := Ext.fetch caller.memory call | throw "missing direct call"
  let m := model (BitVec.ofNat 64 (call + n))
  let check := fun source endPc budget => Leaf.validate m source caller start endPc budget
  if let .error err := check src stop 64 then throw (reprStr err)
  let .error (.unwind (.extent ..)) := check src (stop - 1) 64
    | throw "accepted shorter symbol"
  let .error (.unwind _) := check { src with address := ehAddr + 4096 } stop 64
    | throw "accepted incorrect EH load address"
  let .error .budget := check src stop 1 | throw "accepted truncated execution"
  return ()

end FrameElf

public def main (args : List String) : IO Unit := do
  let file :: fields := args | throw (IO.userError "missing executable")
  let some coordinates := fields.mapM String.toNat? | throw (IO.userError "invalid coordinates")
  if let .error why := FrameElf.run (← IO.FS.readBinFile file) coordinates then
    throw (IO.userError why)
