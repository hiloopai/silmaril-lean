module

public import Silmaril.X86.BufferLeaf.Defs

/-! The System V integer leaf at link-time VA 0x1149 in pyelftools' debuglink
fixture. See tools/debuglink for the fixed upstream revision and ELF check. -/

@[expose] public section

namespace Silmaril.X86.Debuglink

/-- Complete executable span [0x1149, 0x1161), including ENDBR64 and RET. -/
def bytes : List Byte :=
  [0xf3, 0x0f, 0x1e, 0xfa, 0x55, 0x48, 0x89, 0xe5,
   0x89, 0x7d, 0xfc, 0x89, 0x75, 0xf8, 0x8b, 0x55, 0xfc, 0x8b, 0x45, 0xf8,
   0x01, 0xd0, 0x5d, 0xc3]

def sp (m : MState) : Nat := (m.core.read .rsp).toNat

def scratch (s addr : Nat) : Prop := s - 16 ≤ addr ∧ addr < s

/-- The link is the readable, backed little-endian word at entry RSP.
The three scratch slots need permissions but no initial values. -/
structure CallStack (m : MState) (link : Word) : Prop where
  lower : 16 ≤ sp m
  upper : sp m + 8 < Silmaril.Process.addressLimit
  readable : m.memory.Permitted .read (sp m - 16) 16
  writable : m.memory.Permitted .write (sp m - 16) 16
  slot : Ext.HoldsLE m.memory (sp m) 8 link
  separate : m.core.rip.toNat + bytes.length ≤ sp m - 16 ∨ sp m ≤ m.core.rip.toNat

/-- Ordered data accesses, including stores that happen to leave a byte unchanged. -/
def accesses (s : Nat) : List MemEvent.Event :=
  [⟨.store, s - 8, 8, false⟩, ⟨.store, s - 12, 4, false⟩, ⟨.store, s - 16, 4, false⟩,
   ⟨.load, s - 12, 4, false⟩, ⟨.load, s - 16, 4, false⟩,
   ⟨.load, s - 8, 8, false⟩, ⟨.load, s, 8, false⟩]

/-- The machine state just after RET. All ten instruction prestates and the
final state preserve the mappings and every physical byte or hole outside scratch. -/
structure Post (m : MState) (link : Word) (t : MState) : Prop where
  rip : t.core.rip = link
  rsp : sp t = sp m + 8
  rax : t.core.read .rax =
    (((m.core.read .rdi).setWidth 32 + (m.core.read .rsi).setWidth 32).setWidth 64)
  rdx : t.core.read .rdx = ((m.core.read .rdi).setWidth 32).setWidth 64
  preserved : ∀ r, r ≠ .rax → r ≠ .rdx → r ≠ .rsp → t.core.read r = m.core.read r
  flags : t.core.flags = Ext.addFlagsN ((m.core.read .rsi).setWidth 32) ((m.core.read .rdi).setWidth 32)
  fsBase : t.core.fsBase = m.core.fsBase
  trace : BufferLeaf.ReturnsWithAccesses link m t (accesses (sp m))
  prefixes : Silmaril.Machine.Execution.SafePrefixes (Ext.stepOpt link)
    (fun u => m.memory.WritesWithin u.memory (scratch (sp m))) 10 m
  frame : m.memory.WritesWithin t.memory (scratch (sp m))
  slot : Ext.HoldsLE t.memory (sp m) 8 link
  code : Ext.Loaded t.memory m.core.rip bytes

/-- An aligned example with RX code, RW scratch and a read-only caller slot. -/
def caller (x y link : Word) : MState :=
  let s : State := ⟨fun _ => 0, 0x1149, ⟨none, none, none, none, none, none⟩, 0⟩
  let regs := (((s.write .rdi x).write .rsi y).write .rsp 0x8008).write .rbp 0x9000
  let ram := Silmaril.Process.Memory.install {} 0x1149 bytes
  let ram := Silmaril.Process.Memory.install ram 0x7ff8 (List.replicate 16 0)
  ⟨regs, ⟨[⟨0x1149, 24, ⟨true, false, true⟩⟩, ⟨0x7ff8, 16, ⟨true, true, false⟩⟩,
           ⟨0x8008, 8, ⟨true, false, false⟩⟩],
          Silmaril.Process.Memory.install ram 0x8008 (Ext.leBytes link 8)⟩⟩

end Silmaril.X86.Debuglink
