module

public import Silmaril.Elf.Link.Storeld.Upstream.Defs
public import Silmaril.Elf.Link.Storeld.SysLoader.ExampleDefs
public import Silmaril.Elf.Link.Storeld.SysLoader.Sha256

/-! Filesystem mutations of the STORELD1 fixture. The cycle uses a constant test
digest so the graph check is exercised without constructing a SHA fixed point. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Preflight.Example

open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.Storeld.SysLoader.Example (filesystem)
open Silmaril.Process.LPS
open Silmaril.X86.Link (Blob)

def missingFs : Fs.FileSystem := Fs.remove filesystem leafImage.name

def tamperedLeaf : Blob :=
  { leafFile with n := leafFile.n ^^^ (1 <<< (8 * 0x401)) }

def tamperedFs : Fs.FileSystem := Fs.set filesystem leafImage.name tamperedLeaf.bytes.toList

/-- Replace a fixed-width little-endian field. -/
def patch (file : Blob) (off width value : Nat) : Blob :=
  let shift := 8 * off
  let top := shift + 8 * width
  ⟨(file.n % 2 ^ shift) + ((value % (2 ^ (8 * width))) <<< shift) +
    ((file.n >>> top) <<< top), file.len⟩

def cyclicCounter : Blob :=
  let ref := counterImage.metadata.off + counterImage.header.refsOff
  patch (patch counterFile ref hashSize counterDigest.toNat)
    (ref + hashSize) 4 counterImage.header.nameOff

def cyclicFs : Fs.FileSystem := Fs.set filesystem counterImage.name cyclicCounter.bytes.toList

def cycleDigest : SysLoader.DigestFn := fun _ => counterDigest

def malformedRoot : Blob := patch rootFile (rootImage.metadata.off + 32) 4 0xffffffff

def malformedFs : Fs.FileSystem := Fs.set filesystem rootImage.name malformedRoot.bytes.toList

end Silmaril.Elf.Link.Storeld.Preflight.Example
