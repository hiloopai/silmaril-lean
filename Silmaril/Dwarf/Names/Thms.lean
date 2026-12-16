module

public import Silmaril.Dwarf.Names.Defs
public import Silmaril.Dwarf.Names.Aranges.Thms
public import Silmaril.Dwarf.Names.Index.Thms
public import Silmaril.Dwarf.Names.Links.Thms
public import Silmaril.Dwarf.Names.Inventory.Thms
import Silmaril.Proofs.Dwarf.Names.Lookup

/-! # Lookup correctness relative to an independent symbol or interval inventory -/

public section
namespace Silmaril.Dwarf.Names

open Wire

theorem validate_iff {α : Type} [DecidableEq α] (actual expected : List α) :
    validate actual expected = true ↔ Agrees actual expected :=
  Silmaril.Proofs.Dwarf.Names.validate_iff actual expected

theorem name_correct (actual expected : List Symbol) (ok : validate actual expected = true)
    (name : List UInt8) (s : Symbol) :
    s ∈ lookupName actual name ↔ s ∈ expected ∧ s.name = name :=
  Silmaril.Proofs.Dwarf.Names.name_correct actual expected ok name s

theorem address_correct (actual expected : List Range) (ok : validate actual expected = true)
    (pc unit : Nat) :
    unit ∈ lookupAddress actual pc ↔
      ∃ r ∈ expected, r.unit = unit ∧ r.start ≤ pc ∧ pc < r.start + r.size :=
  Silmaril.Proofs.Dwarf.Names.address_correct actual expected ok pc unit

theorem verified_iff {α : Type} [DecidableEq α] (parser : Parser (List α)) (c rest : Cursor)
    (actual expected : List α) :
    verified parser c expected = .ok (some (actual, rest)) ↔
      parser.run c = .ok (actual, rest) ∧ Agrees actual expected :=
  Silmaril.Proofs.Dwarf.Names.verified_iff parser c rest actual expected

end Silmaril.Dwarf.Names
end
