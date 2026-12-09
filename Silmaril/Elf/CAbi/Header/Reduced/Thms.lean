module

public import Silmaril.Elf.CAbi.Header.Reduced.Defs

/-!
# Reduced `Elf64_Ehdr` equivalences

`reinsert` always produces a header in the corresponding profile stage, and
`erase` followed by `reinsert` restores any header that is already in that
stage. Together these give the four `*ReducedEquiv` equivalences.
-/

@[expose] public section
namespace Silmaril.Elf.CAbi.Header

namespace Reduced

/-! ## Raw reconstruction under each stage's fixed-field equalities -/

theorem Magic.reinsert_erase (h : RawEhdr) (hm : HasMagic h) :
    (Magic.erase h).reinsert = h := by
  obtain ⟨⟨⟩⟩ := h; simp only [HasMagic] at hm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hm; rfl

theorem ClassDataVersion.reinsert_erase (h : RawEhdr) (hm : HasMagic h)
    (hc : HasClassDataVersion h) : (ClassDataVersion.erase h).reinsert = h := by
  obtain ⟨⟨⟩⟩ := h; simp only [HasMagic, HasClassDataVersion] at hm hc
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩ := And.intro hm hc; rfl

theorem LinuxAbi.reinsert_erase (h : RawEhdr) (hm : HasMagic h)
    (hc : HasClassDataVersion h) (hl : HasLinuxAbi h) : (LinuxAbi.erase h).reinsert = h := by
  obtain ⟨⟨⟩⟩ := h; simp only [HasMagic, HasClassDataVersion, HasLinuxAbi] at hm hc hl
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := And.intro hm (And.intro hc hl); rfl

theorem X86_64.reinsert_erase (h : RawEhdr) (hm : HasMagic h) (hc : HasClassDataVersion h)
    (hl : HasLinuxAbi h) (hx : IsX86_64 h) : (X86_64.erase h).reinsert = h := by
  obtain ⟨⟨⟩⟩ := h; simp only [HasMagic, HasClassDataVersion, HasLinuxAbi, IsX86_64] at hm hc hl hx
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ :=
    And.intro hm (And.intro hc (And.intro hl hx)); rfl

/-! ## Reinsertion into the proof-carrying subtypes -/

def Magic.toEhdr (m : Magic) : MagicEhdr := ⟨m.reinsert, rfl, rfl, rfl, rfl⟩

def ClassDataVersion.toEhdr (m : ClassDataVersion) : ClassDataVersionEhdr :=
  ⟨⟨m.reinsert, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

def LinuxAbi.toEhdr (m : LinuxAbi) : LinuxAbiEhdr :=
  ⟨⟨⟨m.reinsert, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

def X86_64.toEhdr (m : X86_64) : X86_64Ehdr :=
  ⟨⟨⟨⟨m.reinsert, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, rfl⟩

end Reduced

open Reduced

/-! ## Equivalences with the proof-carrying subtypes -/

def magicReducedEquiv : MagicEhdr ≃ Reduced.Magic where
  toFun h := Magic.erase h.1
  invFun := Magic.toEhdr
  left_inv h := Subtype.ext (Magic.reinsert_erase h.1 h.2)
  right_inv _ := rfl

def classDataVersionReducedEquiv : ClassDataVersionEhdr ≃ Reduced.ClassDataVersion where
  toFun h := ClassDataVersion.erase h.1.1
  invFun := ClassDataVersion.toEhdr
  left_inv h := Subtype.ext <| Subtype.ext <| ClassDataVersion.reinsert_erase h.1.1 h.1.2 h.2
  right_inv _ := rfl

def linuxAbiReducedEquiv : LinuxAbiEhdr ≃ Reduced.LinuxAbi where
  toFun h := LinuxAbi.erase h.1.1.1
  invFun := LinuxAbi.toEhdr
  left_inv h := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    LinuxAbi.reinsert_erase h.1.1.1 h.1.1.2 h.1.2 h.2
  right_inv _ := rfl

def x86_64ReducedEquiv : X86_64Ehdr ≃ Reduced.X86_64 where
  toFun h := X86_64.erase h.1.1.1.1
  invFun := X86_64.toEhdr
  left_inv h := Subtype.ext <| Subtype.ext <| Subtype.ext <| Subtype.ext <|
    X86_64.reinsert_erase h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  right_inv _ := rfl

end Silmaril.Elf.CAbi.Header
