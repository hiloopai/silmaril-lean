module

public import Silmaril.Elf.SymbolCode.Defs
public import Silmaril.Elf.SymbolCode.Window.Thms

import Silmaril.Proofs.Elf.SymbolCode.Bridge

public section

namespace Silmaril.Elf.SymbolCode

/-- **Bridge**: a window of a root's kernel bytes is a read of the file those bytes denote. -/
theorem blobRead_of_win {K : KBytes} {raw : ByteArray} (hK : K.toByteArray = raw)
    {lo hi : Nat} {bs : List UInt8} (h : Win K lo hi bs) :
    Silmaril.Elf.Link.DynElf.blobRead (Silmaril.Elf.blobOf ⟨raw⟩) lo (bs.map (·.toBitVec)).length =
      some (Silmaril.X86.Link.Blob.valueLE (bs.map (·.toBitVec))) :=
  Proofs.Elf.SymbolCode.blobRead_of_win hK h

/-- **Generic composition**: two abstract adjacent window edges of a root, a parse of the file
the root denotes, and a table entry passing the pinned checks give the entry's `SymCode`.
Nothing here mentions a concrete root; a consumer instantiates it with imported edges. -/
theorem symCode_of_adjacent {K : KBytes} {raw : ByteArray} (hK : K.toByteArray = raw)
    {p : Profile} {A : File} (hp : Parses (blobOf ⟨raw⟩) A) (hm : p.Matches A)
    {t i : Nat} {s : Silmaril.Formats.ELF.ObjectSymbol} (he : entryAt A t i = .ok s)
    {name : Silmaril.Formats.ELF.NameBytes} (hn : s.name = name)
    {a b c : Nat} (ho : codeOffset A s = .ok a) (hsz : c - a = s.raw.size)
    {x y : List UInt8} (e₀ : Win K a b x) (e₁ : Win K b c y) :
    SymCode (blobOf ⟨raw⟩) p t i name a ((x ++ y).map (·.toBitVec)) :=
  Proofs.Elf.SymbolCode.symCode_of_adjacent hK hp hm he hn ho hsz e₀ e₁

/-- Name lookup agrees with the table: exactly the entries with that name. -/
theorem mem_namedIn {A : File} {t i : Nat} {n : Silmaril.Formats.ELF.NameBytes} :
    i ∈ namedIn A t n ↔ ∃ s, entryAt A t i = .ok s ∧ s.name = n :=
  Proofs.Elf.SymbolCode.mem_namedIn

end Silmaril.Elf.SymbolCode
