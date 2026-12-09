module

public import Silmaril.Elf.CAbi.Records.Defs
import Silmaril.Proofs.Elf.CAbi.Records.Basic
import Silmaril.Proofs.Elf.CAbi.Records.Dynamic
import Silmaril.Proofs.Elf.CAbi.Records.Note

/-! # ELF64 C ABI record laws

The laws are byte-level.  They establish fixed extents, bounded reads, raw-bit
preservation for nibble fields, and the ELF64 `r_info` split/join convention.
For `Elf64_Dyn` they also give the codec round trip at any offset of a well-formed
buffer, and the checked extent of a successful read. For notes they relate the declared
4- and 8-byte alignment profiles to the original four-byte API.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Records

@[simp] theorem Elf64_Sym.encode_len (value : Elf64_Sym) :
    (Elf64_Sym.encode value).len = 24 := by
  rfl

@[simp] theorem Elf64_Rel.encode_len (value : Elf64_Rel) :
    (Elf64_Rel.encode value).len = 16 := by
  rfl

@[simp] theorem Elf64_Rela.encode_len (value : Elf64_Rela) :
    (Elf64_Rela.encode value).len = 24 := by
  rfl

@[simp] theorem Elf64_Nhdr.encode_len (value : Elf64_Nhdr) :
    (Elf64_Nhdr.encode value).len = 12 := by
  rfl

@[simp] theorem stInfoBinding_set (value binding : UInt8) :
    stInfoBinding (setStInfoBinding value binding) = UInt8.ofNat (binding.toNat % 16) :=
  Proofs.Elf.CAbi.Records.stInfoBinding_set value binding

@[simp] theorem stInfoType_set (value typ : UInt8) :
    stInfoType (setStInfoType value typ) = UInt8.ofNat (typ.toNat % 16) :=
  Proofs.Elf.CAbi.Records.stInfoType_set value typ

@[simp] theorem stOtherVisibility_set (value visibility : UInt8) :
    stOtherVisibility (setStOtherVisibility value visibility) =
      UInt8.ofNat (visibility.toNat % 4) :=
  Proofs.Elf.CAbi.Records.stOtherVisibility_set value visibility

@[simp] theorem setStInfoBinding_stInfoType (value binding : UInt8) :
    stInfoType (setStInfoBinding value binding) = stInfoType value :=
  Proofs.Elf.CAbi.Records.setStInfoBinding_stInfoType value binding

@[simp] theorem setStInfoType_stInfoBinding (value typ : UInt8) :
    stInfoBinding (setStInfoType value typ) = stInfoBinding value :=
  Proofs.Elf.CAbi.Records.setStInfoType_stInfoBinding value typ

@[simp] theorem setStOtherVisibility_high (value visibility : UInt8) :
    (setStOtherVisibility value visibility).toNat / 4 = value.toNat / 4 :=
  Proofs.Elf.CAbi.Records.setStOtherVisibility_high value visibility

@[simp] theorem rInfoSymbol_join (symbol typ : UInt32) :
    rInfoSymbol (joinRInfo symbol typ) = symbol :=
  Proofs.Elf.CAbi.Records.rInfoSymbol_join symbol typ

@[simp] theorem rInfoType_join (symbol typ : UInt32) :
    rInfoType (joinRInfo symbol typ) = typ :=
  Proofs.Elf.CAbi.Records.rInfoType_join symbol typ

@[simp] theorem joinRInfo_split (value : UInt64) :
    joinRInfo (rInfoSymbol value) (rInfoType value) = value :=
  Proofs.Elf.CAbi.Records.joinRInfo_split value

@[simp] theorem Elf64_Dyn.encode_len (value : Elf64_Dyn) :
    (Elf64_Dyn.encode value).len = 16 := by
  rfl

theorem Elf64_Dyn.encode_wf (value : Elf64_Dyn) : (Elf64_Dyn.encode value).wf = true :=
  Proofs.Elf.CAbi.Records.dyn_wf_encode value

theorem Elf64_Dyn.toList_encode (value : Elf64_Dyn) :
    (Elf64_Dyn.encode value).toList =
      KBytes.unpack 8 value.d_tag.toUInt64.toNat ++ KBytes.unpack 8 value.d_un.toNat := rfl

/-- An encoded entry anywhere in a well-formed buffer decodes at its offset. -/
theorem Elf64_Dyn.decode_of_toList {bytes : Bytes} (hw : bytes.wf = true)
    {xs ys : List UInt8} {value : Elf64_Dyn}
    (h : bytes.toList = xs ++ (Elf64_Dyn.encode value).toList ++ ys) :
    Elf64_Dyn.decode bytes xs.length = some value :=
  Proofs.Elf.CAbi.Records.dyn_decode_of_toList hw h

@[simp] theorem Elf64_Dyn.decode_encode (value : Elf64_Dyn) :
    Elf64_Dyn.decode (Elf64_Dyn.encode value) = some value :=
  Proofs.Elf.CAbi.Records.dyn_decode_encode value

/-- A successful read lies inside the buffer. -/
theorem Elf64_Dyn.decode_some_le {bytes : Bytes} {offset : Nat} {value : Elf64_Dyn}
    (h : Elf64_Dyn.decode bytes offset = some value) :
    offset + Elf64_Dyn.byteSize ≤ bytes.len :=
  Proofs.Elf.CAbi.Records.dyn_decode_some_le h

theorem Elf64_Dyn.decode_none_of_lt {bytes : Bytes} {offset : Nat}
    (h : bytes.len < offset + Elf64_Dyn.byteSize) : Elf64_Dyn.decode bytes offset = none :=
  Proofs.Elf.CAbi.Records.dyn_decode_none_of_lt h

/-- A table read succeeds only inside a declared table of whole entries. -/
theorem readTableEntry_some {α : Type} {decode : Bytes → Nat → Option α} {stride : Nat}
    {bytes : Bytes} {base byteLength index : Nat} {value : α}
    (h : readTableEntry decode stride bytes base byteLength index = some value) :
    base + byteLength ≤ bytes.len ∧ byteLength % stride = 0 ∧ index < byteLength / stride ∧
      decode bytes (base + index * stride) = some value :=
  Proofs.Elf.CAbi.Records.readTableEntry_some h

/-! ## Note alignment profiles -/

theorem alignPadding_four (length : Nat) : alignPadding .four length = notePadding length := rfl

theorem alignPadding_lt (align : NoteAlign) (position : Nat) :
    alignPadding align position < align.bytes :=
  Proofs.Elf.CAbi.Records.alignPadding_lt align position

theorem noteDescOffset_aligned (align : NoteAlign) (namesz : Nat) :
    noteDescOffset align namesz % align.bytes = 0 :=
  Proofs.Elf.CAbi.Records.noteDescOffset_aligned align namesz

theorem noteNextOffset_aligned (align : NoteAlign) (namesz descsz : Nat) :
    noteNextOffset align namesz descsz % align.bytes = 0 :=
  Proofs.Elf.CAbi.Records.noteNextOffset_aligned align namesz descsz

theorem noteNextOffset_four (namesz descsz : Nat) :
    noteNextOffset .four namesz descsz =
      Elf64_Nhdr.byteSize + namesz + notePadding namesz + descsz + notePadding descsz :=
  Proofs.Elf.CAbi.Records.noteNextOffset_four namesz descsz

/-- The four-byte profile of the alignment-parametric predicate is the original one. -/
theorem NotePayload.wellFormedAt_four (payload : NotePayload) :
    payload.WellFormedAt .four ↔ payload.WellFormed :=
  Proofs.Elf.CAbi.Records.wellFormedAt_four payload

/-- The four-byte profile of the alignment-parametric decoder is `decodeAligned4`. -/
theorem NotePayload.decodeAligned_four (bytes : Bytes) (offset : Nat) :
    NotePayload.decodeAligned .four bytes offset = NotePayload.decodeAligned4 bytes offset :=
  Proofs.Elf.CAbi.Records.decodeAligned_four bytes offset

theorem NotePayload.paddedSize_of_wellFormedAt {align : NoteAlign} {payload : NotePayload}
    (h : payload.WellFormedAt align) :
    payload.paddedSize =
      noteNextOffset align payload.header.n_namesz.toNat payload.header.n_descsz.toNat :=
  Proofs.Elf.CAbi.Records.paddedSize_of_wellFormedAt h

/-- A decoded note ends inside the buffer, at the next aligned note offset. -/
theorem NotePayload.decodeAligned_some {align : NoteAlign} {bytes : Bytes} {offset : Nat}
    {payload : NotePayload} {next : Nat}
    (h : NotePayload.decodeAligned align bytes offset = some (payload, next)) :
    next ≤ bytes.len ∧
      next = offset + noteNextOffset align payload.header.n_namesz.toNat
        payload.header.n_descsz.toNat :=
  Proofs.Elf.CAbi.Records.decodeAligned_some h

end Silmaril.Elf.CAbi.Records
