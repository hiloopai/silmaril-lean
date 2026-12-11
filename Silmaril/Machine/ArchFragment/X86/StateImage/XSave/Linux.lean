module

public import Silmaril.Machine.ArchFragment.X86.StateImage.XSave.Codec

/-! # Linux v6.12 native user XSAVE envelopes -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.XSave

/-- XFEATURE_MASK_USER_SUPPORTED, including MPX, PKRU and XTILE.
This upper bound does not establish that a bundle is enabled. -/
def linuxUserMask : Mask := 0x602ff

def linuxProfile (p : Profile) : Bool :=
  p.form == .standard && p.pointers == .flat64 &&
    p.storage &&& ~~~linuxUserMask == 0 && p.storage &&& 3 == 3

/-- NT_X86_XSAVE_LAYOUT describes standard offsets only. No compact alignment
or supervisor information can be recovered from this note. -/
def record? (x : Image layoutRecord) : Option Component := do
  let id := (← x.read? "type" 4).toNat
  let size := (← x.read? "size" 4).toNat
  let standard := (← x.read? "offset" 4).toNat
  guard (id ≥ 2 && linuxUserMask.getLsbD id && size > 0 && standard ≥ 576)
  guard ((← x.read? "flags" 4) == 0)
  return { id, size, standard }

/-- Join a complete note descriptor to the externally known OS mask.
Check exact coverage, order, duplicates, truncation and overlap. -/
def noteProfile? (storage : Mask) (descriptor : List UInt8) : Option Profile := do
  let ids := ((List.range 63).drop 2).filter storage.getLsbD
  guard (descriptor.length == ids.length * 16)
  let metadata ← (List.range ids.length).mapM fun i => do
    record? (← decode? layoutRecord ((descriptor.drop (16 * i)).take 16))
  guard (metadata.map Component.id == ids)
  let p : Profile := { form := .standard, storage, metadata }
  guard (linuxProfile p && p.layout?.isSome)
  return p

/-- Complete exported NT_X86_XSTATE / ptrace record. The first software
word encodes the OS mask. This is not the signal-frame convention. -/
def regset? (p : Profile) (bytes : List UInt8) : Option (Snapshot p) := do
  guard (linuxProfile p)
  let s ← inspect? p bytes
  guard ((← s.raw.window? 464 8) == p.storage)
  return s

/-- Native FX-only signal payload. No pointer or frame placement check. -/
def signalFX? (bytes : List UInt8) : Option (Image FPU.fpstate64) := do
  let x ← decode? FPU.fpstate64 bytes
  guard ((← x.window? 464 4) == 0)
  return x

/-- v6.12 save_xstate_epilog also writes magic1 *before* testing use_xsave().
Use only given an external FXSR-without-XSAVE premise. There is no trailer. -/
def signalFxsrOnly? (bytes : List UInt8) : Option (Image FPU.fpstate64) := do
  let x ← decode? FPU.fpstate64 bytes
  let sw ← x.nested? "sw_reserved" swBytes
  guard ((← sw.read? "magic1" 4) == 0x46505853)
  guard ((← sw.read? "extended_size" 4) == 516 && (← sw.read? "xstate_size" 4) == 512)
  return x

/-- Strict complete native extended payload, including both markers.
No fallback to FX, no compat prefix, no emulation of sigreturn. -/
def signal? (p : Profile) (bytes : List UInt8) : Option (Snapshot p) := do
  guard (linuxProfile p)
  let n := bytes.length - 4
  guard (n ≥ 576 && KBytes.leVal (bytes.drop n) == 0x46505845)
  let s ← inspect? p (bytes.take n)
  let sw : Image swBytes := ⟨← s.raw.window? 464 swBytes.size⟩
  guard ((← sw.read? "magic1" 4) == 0x46505853)
  guard ((← sw.read? "extended_size" 4).toNat == bytes.length)
  guard ((← sw.read? "xstate_size" 4).toNat == n)
  guard ((← sw.read? "xfeatures" 8) == p.storage)
  return s

end Silmaril.Machine.ArchFragment.X86.StateImage.XSave
