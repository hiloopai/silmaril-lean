module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Payload.Fields

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info
open Wire (Cursor Endian)
variable {α β : Type}

private def Keeps (p : Read.Parser α) : Prop :=
  ∀ c x rest, p c = .ok (x, rest) → rest.data = c.data ∧ rest.limit = c.limit

private theorem keeps_bind {p : Read.Parser α} {f : α → Read.Parser β}
    (hp : Keeps p) (hf : ∀ x, Keeps (f x)) : Keeps (p >>= f) := by
  intro c y rest ok
  obtain ⟨x, m, hx, hy⟩ := bind_iff.mp ok
  obtain ⟨a, b⟩ := hp _ _ _ hx
  obtain ⟨d, l⟩ := hf x _ _ _ hy
  exact ⟨d.trans a, l.trans b⟩

private theorem keeps_map {p : Read.Parser α} {f : α → β} (hp : Keeps p) :
    Keeps (f <$> p) := by
  intro c y rest ok
  obtain ⟨x, hx, _⟩ := map_iff.mp ok
  exact hp c x rest hx

private theorem keeps_uint (e : Endian) (w : Nat) : Keeps (Read.field (Wire.uint e w)) := by
  intro c x rest ok
  obtain ⟨_, ⟨_, _, _, hd, hl, _⟩, _⟩ := (Wire.uint_iff ..).mp (field_iff.mp ok)
  exact ⟨hd, hl⟩

private theorem keeps_offset (e : Endian) (f : Wire.Format) (s : Wire.Section) :
    Keeps (Read.field (Wire.offset e f s)) := by
  intro c x rest ok
  obtain ⟨_, _, ⟨_, _, _, hd, hl, _⟩, _⟩ := (Wire.offset_iff ..).mp (field_iff.mp ok)
  exact ⟨hd, hl⟩

private theorem keeps_pure (x : α) : Keeps (pure x) := by
  intro c x rest eq
  cases eq; exact ⟨rfl, rfl⟩

private theorem keeps_throw (err : Error) : Keeps (throw err : Read.Parser α) := by
  intro c x rest eq
  contradiction

private theorem keeps_version (e : Endian) : Keeps (Read.header.version e) := by
  unfold Read.header.version
  refine keeps_bind (keeps_uint e 2) ?_
  intro ver
  split <;> first | apply keeps_pure | apply keeps_throw

private theorem keeps_common (e : Endian) (fmt : Wire.Format) (id : UnitId) (v : Version) :
    Keeps (Read.header.common e fmt id v) := by
  cases v <;> simp only [Read.header.common, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  all_goals
    refine keeps_bind ?_ fun k => keeps_bind ?_ fun sizeBefore =>
      keeps_bind (keeps_offset e fmt .abbrev) fun abbr => keeps_bind ?_ fun size => ?_
  all_goals first
    | exact keeps_pure _
    | exact keeps_uint _ _
    | split
      · exact keeps_bind (keeps_throw _) fun _ => keeps_pure _
      · exact keeps_pure _

private theorem keeps_extra (e : Endian) (fmt : Wire.Format) (k : Nat) :
    Keeps (Read.header.extra e fmt k) := by
  unfold Read.header.extra
  split
  all_goals
    repeat' first
      | apply keeps_bind
      | apply keeps_map
      | apply keeps_uint
      | apply keeps_pure
      | apply keeps_throw
      | intro x

theorem header_cursor {e : Endian} {fmt : Wire.Format} {id : UnitId} {c rest : Cursor} {h : Header}
    (ok : Read.header e fmt id c = .ok (h, rest)) :
    rest.data = c.data ∧ rest.limit = c.limit ∧ rest.limit = h.stop ∧ h.id = id := by
  unfold Read.header at ok
  obtain ⟨v, i, hv, tail⟩ := bind_iff.mp ok
  obtain ⟨⟨k, size, abbr⟩, j, hc, tail⟩ := bind_iff.mp tail
  obtain ⟨kind, last, he, tail⟩ := bind_iff.mp tail
  obtain ⟨_, _, eq, result⟩ := bind_iff.mp tail
  cases eq
  dsimp only at result
  split at result
  · cases result
    obtain ⟨a, b⟩ := keeps_version _ _ _ _ hv
    obtain ⟨d, l⟩ := keeps_common _ _ _ _ _ _ _ hc
    obtain ⟨x, y⟩ := keeps_extra _ _ _ _ _ _ he
    exact ⟨x.trans (d.trans a), y.trans (l.trans b), rfl, rfl⟩
  · contradiction

end Silmaril.Proofs.Dwarf.Info.Payload
