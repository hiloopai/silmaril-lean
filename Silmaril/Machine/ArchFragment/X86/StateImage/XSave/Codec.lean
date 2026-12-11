module

public import Silmaril.Machine.ArchFragment.X86.StateImage.XSave.Defs
public import Silmaril.Machine.ArchFragment.X86.StateImage.FPU.Codec

/-! # Strict XSAVE structural checks and partial register views -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.XSave

def stateBV {l : Layout} (x : Image l) : Mask := x.bits.extractLsb' 4096 64

/-- Strict profile for complete images. Ignores neither high reserved bits nor
the distinction between allocated and present components. -/
def headerOK (p : Profile) {l : Layout} (x : Image l) : Bool :=
  stateBV x &&& ~~~p.storage == 0 &&
  x.bits.extractLsb' (8 * 520) 64 == compMask p.form p.storage &&
  x.bits.extractLsb' (8 * 528) 384 == 0

structure Snapshot (p : Profile) where
  layout : Layout
  planned : p.layout? = some layout
  raw : Image layout
  valid : headerOK p raw = true

def inspect? (p : Profile) (bs : List UInt8) : Option (Snapshot p) :=
  match h : p.layout? with
  | none => none
  | some l => do
    let x ← decode? l bs
    if ok : headerOK p x = true then some ⟨l, h, x, ok⟩ else none

namespace Snapshot
variable {p : Profile}

def present (s : Snapshot p) (id : Nat) : Bool := (stateBV s.raw).getLsbD id

/-- Raw storage remains readable even when XSTATE_BV[id] is clear.
This accessor exposes only present components of exactly the requested size. -/
def component? (s : Snapshot p) (id size : Nat) : Option (BitVec (8 * size)) :=
  if s.present id then s.raw.read? (componentName id) size else none

def x87? (s : Snapshot p) : Option X87State.State := do
  guard (s.present 0)
  return FPU.fxState (← s.raw.nested? "i387" (FPU.fx p.pointers))

def xmm? (s : Snapshot p) (i : Fin 16) : Option (BitVec 128) := do
  guard (s.present 1)
  return FPU.xmm (← s.raw.nested? "i387" (FPU.fx p.pointers)) i

/-- This is a conservative presence check, not an MXCSR restore rule. -/
def mxcsr? (s : Snapshot p) (allowed : BitVec 32) : Option (BitVec 32) := do
  guard (s.present 1 || (p.form == .standard && s.present 2))
  FPU.mxcsr? (← s.raw.nested? "i387" (FPU.fx p.pointers)) allowed

def ymm? (s : Snapshot p) (i : Fin 16) : Option (BitVec 256) := do
  let lo ← s.xmm? i
  let hi ← s.component? 2 256
  return hi.extractLsb' (128 * i.val) 128 ++ lo

def zmm? (s : Snapshot p) (i : Fin 32) : Option (BitVec 512) := do
  if h : i.val < 16 then
    let lo ← s.ymm? ⟨i.val, h⟩
    let hi ← s.component? 6 512
    return hi.extractLsb' (256 * i.val) 256 ++ lo
  else
    let hi ← s.component? 7 1024
    return hi.extractLsb' (512 * (i.val - 16)) 512

def opmask? (s : Snapshot p) (i : Fin 8) : Option (BitVec 64) := do
  let ks ← s.component? 5 64
  return ks.extractLsb' (64 * i.val) 64

def pkru? (s : Snapshot p) : Option (BitVec 32) := do
  let w ← s.component? 9 8
  return w.extractLsb' 0 32

def cetUser? (s : Snapshot p) : Option (Image cetUser) := do
  guard (p.form == .compactSupervisor)
  return ⟨← s.component? 11 cetUser.size⟩

def tileConfig? (s : Snapshot p) : Option (Image tileConfig) := do
  return ⟨← s.component? 17 tileConfig.size⟩

/-- Fixed 1024-byte slots, externally specified count. No palette interpretation. -/
def tile? (s : Snapshot p) (count : Nat) (i : Fin count) : Option (Image tile) := do
  let data ← s.component? 18 (count * tile.size)
  return ⟨data.extractLsb' (8 * tile.size * i.val) (8 * tile.size)⟩

end Snapshot
end Silmaril.Machine.ArchFragment.X86.StateImage.XSave
