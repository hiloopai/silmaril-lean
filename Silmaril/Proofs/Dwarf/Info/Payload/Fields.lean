module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Payload
open Wire (Cursor Endian)

variable {α β : Type} {c rest : Cursor}

theorem field_iff {r : Wire.Reader α} {x : α} :
    Read.field r c = .ok (x, rest) ↔ r c = .ok (x, rest) := by
  unfold Read.field
  cases r c <;> simp [Except.mapError]

theorem map_iff {p : Read.Parser α} {f : α → β} {y : β} :
    (f <$> p) c = .ok (y, rest) ↔ ∃ x, p c = .ok (x, rest) ∧ f x = y := by
  change ((p c).map (fun (x, s) => (f x, s))) = _ ↔ _
  cases p c with
  | error err => simp [Except.map]
  | ok pair =>
    obtain ⟨a, b⟩ := pair
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, ⟨rfl, h.2⟩, h.1⟩, by rintro ⟨_, ⟨rfl, rfl⟩, eq⟩; exact ⟨eq, rfl⟩⟩

theorem bind_iff {p : Read.Parser α} {f : α → Read.Parser β} {y : β} :
    (p >>= f) c = .ok (y, rest) ↔
      ∃ x mid, p c = .ok (x, mid) ∧ f x mid = .ok (y, rest) := by
  change ((p c).bind fun (x, s) => f x s) = _ ↔ _
  cases p c with
  | error err => simp [Except.bind]
  | ok pair =>
    obtain ⟨a, b⟩ := pair
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, b, ⟨rfl, rfl⟩, h⟩, by rintro ⟨_, _, ⟨rfl, rfl⟩, eq⟩; exact eq⟩

theorem pure_iff {x y : α} : (pure x : Read.Parser α) c = .ok (y, rest) ↔ x = y ∧ c = rest :=
  by change Except.ok (x, c) = _ ↔ _; simp

theorem length_iff {e : Endian} {w : Option Nat} {n : Nat} :
    Read.blockLength e w c = .ok (n, rest) ↔ Length e w c n rest := by
  cases w <;> simp only [Read.blockLength, Length, field_iff, Wire.uint_iff, Wire.uleb_iff, Unsigned]

theorem payload_iff {e : Endian} {l : Layout} {v : Value} :
    Read.payload e l c = .ok (v, rest) ↔ Encodes e l c v rest := by
  cases l <;> simp only [Read.payload, Encodes, map_iff, Read.stringBytes, field_iff, Wire.uint_iff,
    Wire.address_iff, Wire.uleb_iff, Wire.sleb_iff, Unsigned, Signed, Wire.zbytes_iff, pure_iff]
  case block w =>
    simp only [bind_iff, length_iff, field_iff, Wire.take_iff, pure_iff]
    simp

theorem value_iff {e : Endian} {h : Header} {form : Nat} {ic : Option Int} {v : Value} :
    Read.value e h form ic c = .ok (v, rest) ↔
    ∃ l, layout h form ic = some l ∧ Encodes e l c v rest := by
  unfold Read.value
  cases layout h form ic with
  | none => simp; intro bad; contradiction
  | some l => simp [payload_iff]

end Silmaril.Proofs.Dwarf.Info.Payload
