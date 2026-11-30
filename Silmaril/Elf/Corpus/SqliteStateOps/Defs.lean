module

public import Silmaril.Semantics.StateOps.Defs
public import Silmaril.Machine.SystemV.Abi.Defs
public import Silmaril.X86.Decompile.Region
public import Silmaril.X86.Ext.Wire.Machine
public import Silmaril.X86.Ext.Store

/-! The link-time sites in the pinned SQLite 3.54.1 default x86-64 ELF. -/

@[expose] public section
namespace Silmaril.Elf.Corpus.SqliteStateOps

open Silmaril.Semantics.StateOps
open Silmaril.Machine.SystemV.Abi (CallPlan Object)
open Silmaril.X86 (MState)
open Silmaril.X86.Ext (Stored leBytes)
open Silmaril.X86.Ext.Wire (Decoded)

def sharedCacheRegion : X86.Decompile.Region :=
  ⟨0x11730, [0x89, 0x3d, 0xd6, 0xdf, 0x0f, 0x00, 0x31, 0xc0, 0xc3]⟩

def mutexEnterRegion : X86.Decompile.Region :=
  ⟨0xff50, [0x48, 0x85, 0xff, 0x74, 0x0b, 0xff, 0x25, 0xe5, 0xf6, 0x0f, 0x00,
    0x0f, 0x1f, 0x44, 0x00, 0x00, 0xc3]⟩

def configId : String := "sqlite/3.54.1/amalgamation:sqlite3Config"
def configBase : Nat := 0x10f5c0
def configSize : Nat := 440

def sharedCacheSlot : Nat := configBase + 0x14c
def mutexEnterSlot : Nat := configBase + 0x80

def configLayout : Layout Nat where
  size id := if id = configId then some configSize else none
  storage id := if id = configId then some configBase else none

def sharedCacheABI : CallPlan :=
  ⟨[⟨Object.integer 4, [⟨0, 4, .gp .rdi⟩], none⟩],
    .direct [⟨0, 4, .gp .rax⟩], 0, 16, 1, 0, none⟩

def mutexEnterABI : CallPlan :=
  ⟨[⟨Object.pointer, [⟨0, 8, .gp .rdi⟩], none⟩], .void, 0, 16, 1, 0, none⟩

def sharedCacheSite : Site String CallPlan String :=
  ⟨"sqlite3_enable_shared_cache", sharedCacheRegion.base, sharedCacheABI,
    [⟨configId, 0x14c, 4, .write⟩], none⟩

def mutexEnterOperation : Operation CallPlan String where
  name := "sqlite.xMutexEnter"
  abi := mutexEnterABI
  effects := ["mutex.acquire"]
  contract := "sqlite/mutex-enter/v1"
  capability := "sqlite/live-mutex/enter"

def mutexEnterSite : Site String CallPlan String :=
  ⟨"sqlite3_mutex_enter", mutexEnterRegion.base + 5, mutexEnterABI,
    [⟨configId, 0x80, 8, .read⟩], some (.tail, mutexEnterOperation)⟩

/-- Project the two supported decoded instruction shapes to byte accesses.
The coordinates are the ELF's link-time VAs. -/
def footprintAt (pc : Nat) (decoded : Decoded) : Option (Footprint Nat) := do
  let (operand, width, direction, transfer) ← match decoded.instr with
    | .canonical (.mov sz (.mem operand) _) => some (operand, sz.bytes, .write, none)
    | .jmpRM (.mem operand) => some (operand, 8, .read, some .tail)
    | _ => none
  if operand.base = .rip ∧ operand.index = none then
    let next := BitVec.ofNat 64 (pc + decoded.length)
    let address := next + operand.disp.signExtend 64
    some ⟨[⟨address.toNat, width, direction⟩], transfer⟩
  else none

/-- This adapter covers the two selected instruction starts. -/
def recognize (caller : String) (address : Nat) : Option (Footprint Nat) := do
  let bytes ←
    if caller = sharedCacheSite.caller ∧ address = sharedCacheSite.address then
      some sharedCacheRegion.bytes
    else if caller = mutexEnterSite.caller ∧ address = mutexEnterSite.address then
      some (mutexEnterRegion.bytes.drop 5)
    else none
  footprintAt address (← X86.Ext.Wire.decode bytes)

/-- A sequential memory postcondition for the store at the entry.
The input is the low 32 bits of the incoming System V argument register. -/
def sharedCacheWrite (before after : MState) : Prop :=
  Stored before.memory after.memory sharedCacheSlot
    (leBytes (((before.core.read .rdi).setWidth 32).setWidth 64) 4)

end Silmaril.Elf.Corpus.SqliteStateOps
