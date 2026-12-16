module

public import Silmaril.Dwarf.Macros.Operands
import Silmaril.Dwarf.Info.Thms
import Silmaril.Proofs.Dwarf.Macros.Grammar
import Silmaril.Proofs.Dwarf.Macros.Objects

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf Silmaril.Dwarf.Macros

variable {home : Home} {peer : Option Peer} {bs : Bytes}

theorem peerText_sound {off : Nat} (ok : peerText peer off = .ok bs) :
    ∃ p, peer = some p ∧ Info.StoredString p.image.sections ⟨.str, off⟩ bs := by
  simp only [peerText, bind_ok, require_ok, mapError_ok] at ok
  obtain ⟨p, selected, found⟩ := ok
  exact ⟨p, selected, Info.stringAt_sound found⟩

theorem text_sound {owner : Bool} {op : Operand} (ok : text home peer owner op = .ok bs) :
    OperandBytes home peer owner op bs := by
  cases owner <;> cases op <;> simp only [text] at ok
  case false.literal | true.literal =>
    cases Except.ok.inj ok
    exact .literal _ _
  case false.localString =>
    split at ok
    · contradiction
    · exact .localString (by assumption) (Info.stringAt_sound ((mapError_ok ..).mp ok))
  case false.supplementary =>
    split at ok
    · contradiction
    · obtain ⟨_, p, str⟩ := peerText_sound ok
      exact .supplementary (by assumption) p str
  case false.indexed => exact .indexed (Info.string_sound ((mapError_ok ..).mp ok))
  case true.localString =>
    obtain ⟨_, p, str⟩ := peerText_sound ok
    exact .peerLocal p str
  all_goals contradiction

end Silmaril.Proofs.Dwarf.Macros
