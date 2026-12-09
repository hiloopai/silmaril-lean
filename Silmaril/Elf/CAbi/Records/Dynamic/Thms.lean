module

public import Silmaril.Elf.CAbi.Records.Dynamic.Defs
import Silmaril.Proofs.Elf.CAbi.Records.Dynamic

/-! # Dynamic entries: what the raw and typed views preserve

`classify` and `DynEntry.toRaw` lose nothing: every raw entry is recovered from its
classification, and a known tag classifies as itself with its union storage unchanged.
The union readings only reinterpret the stored word.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Records

@[simp] theorem DynTag.ofRaw_raw (tag : DynTag) : DynTag.ofRaw tag.raw = some tag :=
  Proofs.Elf.CAbi.Records.dynTag_ofRaw_raw tag

theorem DynTag.raw_of_ofRaw {raw : Int64} {tag : DynTag} (h : DynTag.ofRaw raw = some tag) :
    tag.raw = raw :=
  Proofs.Elf.CAbi.Records.dynTag_raw_of_ofRaw h

theorem DynTag.raw_injective {a b : DynTag} (h : a.raw = b.raw) : a = b := by
  have := DynTag.ofRaw_raw a; rw [h, DynTag.ofRaw_raw] at this; exact (Option.some.inj this).symm

@[simp] theorem DynEntry.toRaw_classify (entry : Elf64_Dyn) : entry.classify.toRaw = entry :=
  Proofs.Elf.CAbi.Records.dyn_toRaw_classify entry

@[simp] theorem Elf64_Dyn.classify_known (tag : DynTag) (d_un : UInt64) :
    (⟨tag.raw, d_un⟩ : Elf64_Dyn).classify = .known tag d_un :=
  Proofs.Elf.CAbi.Records.dyn_classify_known tag d_un

/-- Classifying a typed entry gives it back, provided an `.other` entry really has an
unknown tag (the form `classify` produces). -/
theorem Elf64_Dyn.classify_toRaw (entry : DynEntry)
    (h : ∀ raw, entry = .other raw → DynTag.ofRaw raw.d_tag = none) :
    entry.toRaw.classify = entry :=
  Proofs.Elf.CAbi.Records.dyn_classify_toRaw entry h

@[simp] theorem Elf64_Dyn.d_val_ofVal (tag : Int64) (value : UInt64) :
    (Elf64_Dyn.ofVal tag value).d_val = value := rfl

@[simp] theorem Elf64_Dyn.d_ptr_ofPtr (tag : Int64) (ptr : DynPtr) :
    (Elf64_Dyn.ofPtr tag ptr).d_ptr = ptr := rfl

/-- Both readings expose the same stored bits. -/
theorem Elf64_Dyn.d_ptr_fileAddr (entry : Elf64_Dyn) : entry.d_ptr.fileAddr = entry.d_val := rfl

theorem Elf64_Dyn.gabiValue_val {entry : Elf64_Dyn} {value : UInt64}
    (h : entry.gabiValue = some (.val value)) : value = entry.d_un :=
  Proofs.Elf.CAbi.Records.dyn_gabiValue_val h

theorem Elf64_Dyn.gabiValue_ptr {entry : Elf64_Dyn} {ptr : DynPtr}
    (h : entry.gabiValue = some (.ptr ptr)) : ptr.fileAddr = entry.d_un :=
  Proofs.Elf.CAbi.Records.dyn_gabiValue_ptr h

end Silmaril.Elf.CAbi.Records
