module

public import Silmaril.Elf.Link.Storeld.SysLoader.Defs
public import Silmaril.Elf.Link.Storeld.Example.Defs

/-! The Phase 1 fixture files as an LPS file-system image and loader inputs. -/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.SysLoader.Example

open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Process (Memory)
open Silmaril.Process.LPS

def filesystem : Fs.FileSystem :=
  Fs.set (Fs.set (Fs.set [] leafImage.name leafFile.bytes.toList)
    counterImage.name counterFile.bytes.toList) rootImage.name rootFile.bytes.toList

def place (i : closure.Index) : Placement :=
  ⟨atOffset 0xa00000 (4096 * i.val), 3, 0x300000, 0xa03000⟩

def upstreamOrder : List closure.Index := [closure.root, counterIndex, leafIndex]

def initialModel : Model :=
  (mkModel [(0, .channel 0), (1, .channel 1), (2, .channel 2)]
    ⟨[(0x900000, 4096), (0xa00000, 16384)], [], [], 0, 0, 0x10000000, 0x300000, 0x2000000⟩
    InputStream.eof filesystem none none none).withAddressSpace x86AddressSpace

def initialMemory : Memory :=
  let buffers := [⟨0x900000, 4096, ⟨true, true, false⟩⟩, ⟨0xa00000, 16384, ⟨true, true, false⟩⟩]
  let stack := Memory.install ∅ initialSP.toNat (Silmaril.X86.Ext.leBytes returnPC 8)
  let strings := (List.finRange closure.nodes.size).foldl (fun backing i =>
    let name : Fs.Path := (closure.node i).image.name
    Memory.install backing (place i).path.toNat (name ++ [0])) stack
  ⟨buffers, Memory.install strings 0xa03000 (List.replicate 144 0)⟩

def initial : State := ⟨initialModel, initialMemory⟩

def returnFrame (a : Nat) : Prop :=
  initialSP.toNat ≤ a ∧ a < initialSP.toNat + 8

end Silmaril.Elf.Link.Storeld.SysLoader.Example
