module

public import Silmaril.X86.CPUID.Pages
public import Silmaril.X86.CPUID.Codec
public import Silmaril.X86.CPUID.Specs.Defs

/-! Lossless CPUID pages as exact register observations and oracle replies. -/

@[expose] public section
namespace Silmaril.X86.CPUID

open Machine.ArchFragment (Bijection)
open Pages

/-- Compose the proved word inverses with the four-register codec. -/
instance (priority := low) Pages.WordCodec.bijection {α : Type} [WordCodec α] :
    Bijection α (Registers Sets.output) :=
  outputCodec ⟨WordCodec.toWords, WordCodec.ofWords, WordCodec.of_to, WordCodec.to_of⟩

instance : Bijection Payload12 (Registers Sets.vendor) :=
  Bijection.via (show Payload12 ≃ VendorTriple from
    ⟨Payload12.pack, Payload12.unpack, Payload12.unpack_pack, Payload12.pack_unpack⟩)

def Specs.TypedResult.pageEquiv (t : Specs.TypedQuery) : Specs.TypedResult t ≃ Data t.raw :=
  ⟨fun r => Pages.decode t.raw r.words, fun x => ⟨Pages.encode x⟩, fun _ => rfl, fun _ => rfl⟩

/-- The total raw reply retains both inputs, including for a fallback. -/
def CPUIDImplementation.page (c : CPUIDImplementation) (q : CPUIDQuery) : Data q :=
  Pages.decode q (c.result q)

def CPUIDImplementation.ofPages (f : (q : CPUIDQuery) → Data q) : CPUIDImplementation :=
  ⟨fun q => Pages.encode (f q)⟩

/-- Policy-only admission, also usable for deliberately synthetic tables. -/
def CPUIDImplementation.policyPage? (c : CPUIDImplementation) (p : Specs.QueryPolicy)
    (q : CPUIDQuery) : Option (Data q) :=
  (p.read? c.result q).map (Pages.decode q)

/-- Apply the same architectural enumeration guard as feature coordinates. -/
def CPUIDImplementation.page? (c : CPUIDImplementation) (p : Specs.QueryPolicy)
    (q : CPUIDQuery) : Option (Data q) :=
  (p.checkedRead? c.result q).map (Pages.decode q)

end Silmaril.X86.CPUID
