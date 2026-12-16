module

public import Silmaril.Dwarf.Names.Aranges.Defs
import Silmaril.Proofs.Dwarf.Names.Aranges.Grammar
import Silmaril.Dwarf.Wire.Thms

/-! # Set-relative alignment, exact consumption and representability -/

public section
namespace Silmaril.Proofs.Dwarf.Names.Aranges
open Silmaril.Dwarf.Wire Silmaril.Dwarf.Names.Aranges

variable {e : Endian} {h : Header} {c d : Cursor} {xs : List Item} {t : Table}

theorem aligned (pos : 0 < h.addressSize) :
    h.padding < h.stride ∧ (h.size + h.padding) % h.stride = 0 := by
  have nz : 0 < h.stride := by unfold Header.stride; omega
  have lt := Nat.mod_lt h.size nz
  have small : h.padding < h.stride := by
    dsimp only [Header.padding]
    split <;> omega
  refine ⟨small, ?_⟩
  rw [Nat.add_mod, Nat.mod_eq_of_lt small]
  by_cases hz : h.size % h.stride = 0
  · simp [Header.padding, hz]
  · have eq : h.size % h.stride + h.padding = h.stride := by
      simp only [Header.padding, hz, ite_false]
      omega
    rw [eq, Nat.mod_self]

private theorem header_span (fields : h.Fields e c d) :
    Advanced c d (2 + h.format.offsetSize + 2 + h.padding) := by
  obtain ⟨_, a, b, g, z, gap, ⟨_, ⟨_, _, _, hv⟩, _⟩, ⟨_, ⟨_, _, _, hu⟩, _⟩,
    ⟨_, ⟨_, _, _, hw⟩, _⟩, ⟨_, ⟨_, _, _, hs⟩, _⟩, _, _, _, hg⟩ := fields
  unfold Advanced at *
  exact ⟨by grind, by omega, by omega⟩

theorem run_span (ok : Run e h c xs d) : Advanced c d ((xs.length + 1) * h.stride) := by
  induction ok with
  | stop hx => simpa using tuple_span hx
  | next fields _ _ ih =>
    obtain ⟨hd, hl, hp⟩ := tuple_span fields
    obtain ⟨hd', hl', hp'⟩ := ih
    refine ⟨hd'.trans hd, hl'.trans hl, ?_⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

theorem extent (ok : Encodes e c t d) :
    Advanced c d t.size ∧ c.pos < d.pos ∧ d.pos ≤ c.limit := by
  obtain ⟨n, mid, payload, first, stop, len, part, hh, hr, done⟩ := ok
  obtain ⟨⟨hd, hl, hp⟩, _⟩ := length_span _ _ _ _ _ len
  obtain ⟨_, origin, bound, hd', hl', hp'⟩ := part
  obtain ⟨_, lim, start⟩ := header_span hh
  obtain ⟨_, last, finish⟩ := run_span hr
  have := d.bounded.1
  unfold Table.size Header.size
  exact ⟨⟨hd'.trans hd, hl'.trans hl, by omega⟩, by omega, by omega⟩

theorem valid_items (ok : Run e h c xs d) :
    ∀ x ∈ xs, x.Valid h ∧ x.segment < 256 ^ h.segmentSize ∧ x.size < 256 ^ h.addressSize := by
  induction ok with
  | stop => simp
  | next fields valid _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨_, _, ⟨_, _, hs, _⟩, _, ⟨_, _, hn, _⟩⟩ := fields
      exact ⟨valid, hs, hn⟩
    · exact ih x hx

theorem total {p : Silmaril.Dwarf.Info.Profile} {cat : Silmaril.Dwarf.Info.Catalog} {obj : Nat}
    {ws : List Inventory} {ts : List Table} (ok : Complete e p cat obj c ws ts) :
    ts.length = ws.length ∧ c.pos + (ts.map Table.size).sum = c.limit := by
  induction ok with
  | done eq => simp [eq]
  | next enc _ _ ih =>
    obtain ⟨⟨_, limit, pos⟩, _⟩ := extent enc
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

end Silmaril.Proofs.Dwarf.Names.Aranges
