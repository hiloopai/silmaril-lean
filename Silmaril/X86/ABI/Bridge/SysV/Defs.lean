module

public import Silmaril.X86.ABI.Bridge.Defs
public import Silmaril.X86.ABI.SysV.Contract.Defs

/-! System V storage cells as typed x86 register observations. -/

@[expose] public section
namespace Silmaril.X86.ABI.SysV.Bridge

open Registers (Register RegisterSet)
open SysV.Contract (Cell width)

/-- Storage names used by the ABI. ST(i) denotes a logical x87 stack entry. -/
def pool : RegisterSet
  | .gpr (.q _) | .rip | .extended (.zmm _) | .extended (.st _) => true
  | _ => false

def readCell (s : Contract.State) : (r : Register) → pool r = true → r.Value
  | .gpr (.q r), _ => s.machine.core.read r
  | .rip, _ => s.machine.core.rip
  | .extended (.zmm i), _ => s.vectors i.val
  | .extended (.st i), _ => s.x87 i.val

instance : Registers.Implements Contract.State pool :=
  ⟨fun s r => readCell s r.val r.property⟩

def key : (r : Cell) → 0 < width r → {k // pool k = true}
  | .gp r, _ => ⟨.gpr (.q r), rfl⟩
  | .rip, _ => ⟨.rip, rfl⟩
  | .vector i, h => ⟨.zmm ⟨i, by simp only [width] at h; split at h <;> omega⟩, rfl⟩
  | .x87 i, h => ⟨.st ⟨i, by simp only [width] at h; split at h <;> omega⟩, rfl⟩

def bank : Bank width pool where
  key := key
  size r h := by
    cases r <;> simp_all [width, key, Register.width, Registers.GprView.width, Registers.ExtendedReg.width]
    all_goals simp only [width] at h; split at h <;> omega

def alRange : RegRange width := ⟨.gp .rax, ⟨0, 8, by decide⟩⟩

/-- Only cells needed by the listed slices, plus an independent byte reader
for stack slots and indirect results. The object type determines padding
masks and legal representations. -/
structure Storage (t : Ty) (rs : List Range) where
  cells : X86.Registers (bank.selection (Contract.slices rs))
  memory : Nat → Nat → Option Nat

def storage (t : Ty) (rs : List Range) (st : Contract.State) : Storage t rs :=
  ⟨Registers.selected (bank.subset _) st, readMemory st⟩

/-- The same cells, with the native output observer for indirect results.
A write-only result buffer need not permit a load. -/
def outputStorage (t : Ty) (rs : List Range) (st : Contract.State) : Storage t rs :=
  ⟨Registers.selected (bank.subset _) st,
    fun addr count => observeOutput st ⟨0, count, .memory addr⟩⟩

def Storage.read {t : Ty} {rs : List Range} (x : Storage t rs) : Reader := fun r =>
  match r.source with
  | .memory addr => x.memory addr r.bytes
  | .register loc => do
    let b ← Contract.registerSlice loc r.bytes
    if h : bank.selection (Contract.slices rs) (bank.name b) then
      return (bank.slice b x.cells h).toNat
    else none

/-- No inverse is assumed for masked padding or for alternative union tags. -/
instance (t : Ty) (rs : List Range) : t.Value -|> Storage t rs :=
  ⟨fun value x => Encodes t value (gather x.read rs)⟩

end Silmaril.X86.ABI.SysV.Bridge
