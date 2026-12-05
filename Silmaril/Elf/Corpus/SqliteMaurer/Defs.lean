module

public import Silmaril.Elf.Corpus.SqliteStateOps.Defs
public import Silmaril.Elf.Corpus.SqliteMutex.Unlock.Defs
public import Silmaril.Process.Mt.MaurerSqlite.Defs
public import Silmaril.Process.Mt.X86.Defs

/-! The SC boundary between the pinned SQLite instructions and the partial
connection protocol. Library and mutex targets remain process callouts. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteMaurer

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env)
open Silmaril.X86 (Word)


/-- The executable regions needed by the three selected leaves. -/
structure Loaded (m : Memory) : Prop where
  cache : SqliteStateOps.sharedCacheRegion.LoadedIn m
  enter : SqliteStateOps.mutexEnterRegion.LoadedIn m
  leave : SqliteMutex.region.LoadedIn m
  callback : m.fetchBytes SqliteMutex.Unlock.callbackAddress.toNat
    SqliteMutex.Unlock.callbackBytes.length = some SqliteMutex.Unlock.callbackBytes
  plt : m.fetchBytes SqliteMutex.Unlock.pltAddress.toNat
    SqliteMutex.Unlock.pltBytes.length = some SqliteMutex.Unlock.pltBytes

/-- These PCs are executed as ordinary instructions in the chosen environment. -/
def PlainAt (X : Env Unit) (pc : Word) : Prop :=
  X.prims.find? (·.1 == pc) = none ∧ X.libs.find? (·.1 == pc) = none

def atRip (c : Core) (rip : Word) : Core :=
  { c with core := { c.core with rip } }

/-- The uISA has this unique outcome at an ordinary instruction. -/
def PlainStep (X : Env Unit) (c : Core) (m : Memory) (c' : Core) (m' : Memory) : Prop :=
  ∀ t o, (X86.mtX X).step t c m () o ↔ o = .step c' (X.acc c m) m'

/-- Consecutive ordinary retirements of a single thread, with the other
threads held fixed. The list length is the number of instructions retired. -/
inductive Retires (X : Env Unit) : List Word → Core → Memory → Core → Memory → Prop
  | nil {c m} : Retires X [] c m c m
  | cons {pcs c c' c'' m m' m''} :
      PlainStep X c m c' m' →
      Retires X pcs c' m' c'' m'' →
      Retires X (c.core.rip :: pcs) c m c'' m''

def cachePCs : List Word := [0x11730, 0x11736, 0x11738]

/-- Every byte outside the four-byte cache store, including the remainder of
the caller's stack and the executable code, is treated as a frame. -/
def CacheOutside (a : Nat) : Prop :=
  a < SqliteStateOps.sharedCacheSlot ∨ SqliteStateOps.sharedCacheSlot + 4 ≤ a

/-- The wrappers have one common instruction layout. -/
inductive Wrapper where
  | enter | leave

def Wrapper.code : Wrapper → Silmaril.X86.Decompile.Region
  | .enter => SqliteStateOps.mutexEnterRegion
  | .leave => SqliteMutex.region

def Wrapper.slot : Wrapper → Word
  | .enter => BitVec.ofNat 64 SqliteStateOps.mutexEnterSlot
  | .leave => SqliteMutex.slot

def Wrapper.prim : Wrapper → Prim.Std
  | .enter => .mutexLock
  | .leave => .mutexUnlock

def Wrapper.pc (w : Wrapper) (offset : Nat) : Word :=
  BitVec.ofNat 64 (w.code.base + offset)

def Wrapper.dispatchPCs (w : Wrapper) : List Word :=
  [w.pc 0, w.pc 3, w.pc 5]

def Wrapper.returnPCs (w : Wrapper) : List Word :=
  [w.pc 0, w.pc 3, w.pc 16]

/-- The complete nonnull instruction path up to the primitive cut. -/
def Wrapper.tailPCs (w : Wrapper) : List Word :=
  w.dispatchPCs ++ match w with
    | .enter => []
    | .leave => [SqliteMutex.Unlock.callbackAddress, SqliteMutex.Unlock.pltAddress]

/-- Eager runtime bindings used by the nonnull path. -/
def Wrapper.Bound (w : Wrapper) (m : Memory) (target : Word) : Prop :=
  match w with
  | .enter => Silmaril.X86.Ext.loadN m w.slot 8 = some target
  | .leave => Silmaril.X86.Ext.loadN m w.slot 8 = some SqliteMutex.Unlock.callbackAddress ∧
    Silmaril.X86.Ext.loadN m (BitVec.ofNat 64 SqliteMutex.Unlock.jumpSlot.off) 8 = some target

def stackReturn (c : Core) (m : Memory) (ra : Word) : Prop :=
  m.readBytes (c.core.read .rsp).toNat 8 =
    some (Silmaril.Machine.LittleEndian.encodeWords [ra])

/-- The SysV observations of a mutex primitive and its stack return. -/
def BoundPrimitive (X : Env Unit) (call : Prim.Std) (c : Core) (m : Memory)
    (ra : Word) : Prop :=
  ∀ t o, (X86.mtX X).step t c m () o ↔
    ∃ k, (∀ r, X86.PrimRet c.core ra r (k r)) ∧
      o = .prim call.id (X86.callArgs c.core) k

abbrev Config := X86.XCfg Unit

/-- A retirement keeps the caller's process metadata and other thread records. -/
def resume (C : Config) (t : Nat) (r : TRec Core) (c : Core) (m : Memory) : Config :=
  { C with th := setTh C.th t { r with st := .run c }, ms := m }

def Wrapper.ownerAfter (w : Wrapper) (t : Nat) : Option (Nat × Nat) :=
  match w with
  | .enter => some (t, 1)
  | .leave => none

def Wrapper.enabled (w : Wrapper) (t : Nat) (lock : Word) (ps : PrimSt) : Prop :=
  match w with
  | .enter => ps.locks lock.toNat = none
  | .leave => ps.locks lock.toNat = some (t, 1)

end Silmaril.Elf.Corpus.SqliteMaurer
