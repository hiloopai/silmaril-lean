module

public import Silmaril.Elf.Link.Storeld.Compose.Defs

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Example

open Silmaril.Elf.Link.Dyn.LibMod (LibModule)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.X86

def leafBase : Word := 0x400000
def counterBase : Word := 0x500000
def rootBase : Word := 0x600000
def initialSP : Word := 0x900008
def returnPC : Word := 0x800000
def codeOffset : Nat := 0x400
def counterAddr : Word := 0x502000

def noScratch (_ : Nat) : Prop := False

def stackReady (s : PState) : Prop :=
  s.m.core.read .rsp = initialSP ∧ s.m.memory.readBytes initialSP.toNat 8 = some (Ext.leBytes returnPC 8)

def returnedSeven (t : PState) : Prop :=
  t.m.core.rip = returnPC ∧ t.m.core.read .rsp = initialSP + 8 ∧ t.m.core.read .rax = 7

def counterValue (s : PState) : Option Word :=
  Ext.loadN s.m.memory counterAddr 8

def leafContract : CallContract :=
  ⟨stackReady, fun _ t => returnedSeven t⟩

/-- The public contract of increment. The importer uses this relation even when
it has no access to the implementation file. -/
def counterContract : CallContract :=
  ⟨stackReady, fun s t => returnedSeven t ∧
    ∃ n, counterValue s = some n ∧ counterValue t = some (n + 1)⟩

def trivialLibrary (im : Image) (base : Word) : LibModule where
  own _ := im.owns base
  Inv _ := True
  local_ := fun _ _ _ _ _ _ => ⟨True.intro, rfl⟩
  fns := []

/-- Assemble disjoint byte extents into a Blob. Each extent is a little-endian
integer, so the zero padding between program headers, metadata and code is implicit. -/
def fixtureBlob (len : Nat) (extents : List (Nat × Nat)) : X86.Link.Blob :=
  ⟨extents.foldl (fun n (off, bytes) => n ||| (bytes <<< (8 * off))) 0, len⟩

end Silmaril.Elf.Link.Storeld.Example
