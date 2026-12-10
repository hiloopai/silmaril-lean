module

public import Silmaril.X86.CPUID.Pages.Id
public import Silmaril.X86.CPUID.Pages.Leaf1

/-! # Layouts of CPUID output words -/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

open Silmaril.Bitfield

/-- Position in the four-word observation, independent of register transport. -/
inductive Output where
  | eax | ebx | ecx | edx
  deriving DecidableEq, Repr

def Output.get (w : CPUIDWords) : Output → UInt32
  | .eax => w.eax
  | .ebx => w.ebx
  | .ecx => w.ecx
  | .edx => w.edx

def reservedWord : Layout 32 := bit_layout% 32 { _ : 0 + 32 }
def unlistedWord : Layout 32 := bit_layout% 32 {}

structure Schema where
  eax : Layout 32 := unlistedWord
  ebx : Layout 32 := unlistedWord
  ecx : Layout 32 := unlistedWord
  edx : Layout 32 := unlistedWord

def Schema.get (schema : Schema) : Output → Layout 32
  | .eax => schema.eax
  | .ebx => schema.ebx
  | .ecx => schema.ecx
  | .edx => schema.edx

/-- A resolved field carries its bounds into native extraction. -/
structure Field where
  output : Output
  size : Nat
  slice : Slice 32 size
  deriving Repr, DecidableEq

def Field.get (f : Field) (w : CPUIDWords) : UInt32 :=
  Native.extract (f.output.get w) f.slice

theorem Field.get_eq (f : Field) (w : CPUIDWords) :
    (f.get w).toBitVec = ((f.output.get w).toBitVec.extractLsb' f.slice.lo f.size).setWidth 32 :=
  Native.extract_eq f.slice (f.output.get w)

def Schema.lookup (schema : Schema) (name : String) : Option Field := do
  for o in [Output.eax, .ebx, .ecx, .edx] do
    let layout := schema.get o
    for h : s in layout.spans do
      if s.role == .named name then
        have bounds := layout.bounds s h
        return ⟨o, s.size, ⟨s.lo, bounds.1, bounds.2⟩⟩
  none

def Schema.role (schema : Schema) (o : Output) (i : Fin 32) : Role :=
  let span := (schema.get o).spans.find? fun s => s.lo ≤ i.val && i.val < s.lo + s.size
  (span.map (·.role)).getD .unlisted

namespace Schema

def vendor : Schema where
  eax := bit_layout% 32 { maximum : 0 + 32 }
  ebx := bit_layout% 32 { vendor0 : 0 + 32 }
  ecx := bit_layout% 32 { vendor2 : 0 + 32 }
  edx := bit_layout% 32 { vendor1 : 0 + 32 }

def version : Schema := ⟨Leaf1Eax.layout, Leaf1Ebx.layout, Leaf1Ecx.layout, Leaf1Edx.layout⟩

def brand : Schema where
  eax := bit_layout% 32 { word0 : 0 + 32 }
  ebx := bit_layout% 32 { word1 : 0 + 32 }
  ecx := bit_layout% 32 { word2 : 0 + 32 }
  edx := bit_layout% 32 { word3 : 0 + 32 }

end Schema
end Silmaril.X86.CPUID.Pages
