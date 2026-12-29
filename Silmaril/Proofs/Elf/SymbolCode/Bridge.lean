module

public import Silmaril.Elf.SymbolCode.Defs
import Silmaril.Elf.SymbolCode.Window.Thms
import Silmaril.Elf.Staged.Reader.Thms
import Silmaril.Prelude.Bytes.Thms

@[expose] public section

namespace Silmaril.Proofs.Elf.SymbolCode

open Silmaril Silmaril.Elf Silmaril.Elf.SymbolCode

theorem valueLE_map (bs : List UInt8) :
    Silmaril.X86.Link.Blob.valueLE (bs.map (·.toBitVec)) = KBytes.leVal bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Silmaril.X86.Link.Blob.valueLE, KBytes.leVal, ih]

theorem blobRead_of_win {K : KBytes} {raw : ByteArray} (hK : K.toByteArray = raw)
    {lo hi : Nat} {bs : List UInt8} (h : Win K lo hi bs) :
    Silmaril.Elf.Link.DynElf.blobRead (Silmaril.Elf.blobOf ⟨raw⟩) lo (bs.map (·.toBitVec)).length =
      some (Silmaril.X86.Link.Blob.valueLE (bs.map (·.toBitVec))) := by
  rw [valueLE_map, List.length_map, win_length h]
  exact Silmaril.Elf.Staged.Reader.sub_kbytes h.1 hK _ _ _ (readLE_of_win h)

theorem mem_namedIn {A : File} {t i : Nat} {n : Silmaril.Formats.ELF.NameBytes} :
    i ∈ namedIn A t n ↔ ∃ s, entryAt A t i = .ok s ∧ s.name = n := by
  unfold namedIn entryAt
  split
  · rename_i es _
    simp only [List.mem_map, List.mem_filter, beq_iff_eq, List.mem_zipIdx_iff_getElem?]
    constructor
    · rintro ⟨⟨s, j⟩, ⟨h, rfl⟩, rfl⟩; simp_all
    · rintro ⟨s, h, rfl⟩
      split at h <;> simp_all
  · simp

theorem symCode_of_adjacent {K : KBytes} {raw : ByteArray} (hK : K.toByteArray = raw)
    {p : Profile} {A : File} (hp : Parses (blobOf ⟨raw⟩) A) (hm : p.Matches A)
    {t i : Nat} {s : Silmaril.Formats.ELF.ObjectSymbol} (he : entryAt A t i = .ok s)
    {name : Silmaril.Formats.ELF.NameBytes} (hn : s.name = name)
    {a b c : Nat} (ho : codeOffset A s = .ok a) (hsz : c - a = s.raw.size)
    {x y : List UInt8} (e₀ : Win K a b x) (e₁ : Win K b c y) :
    SymCode (blobOf ⟨raw⟩) p t i name a ((x ++ y).map (·.toBitVec)) := by
  have e := win_adjacent e₀ e₁
  refine ⟨A, hp, hm, s, he, hn, ho, ?_, blobRead_of_win hK e⟩
  rw [List.length_map, win_length e, hsz]

end Silmaril.Proofs.Elf.SymbolCode
