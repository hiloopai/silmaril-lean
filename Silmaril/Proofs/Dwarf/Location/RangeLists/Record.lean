module

public import Silmaril.Dwarf.Location.RangeLists.Grammar.Defs
import Silmaril.Proofs.Dwarf.Location.RangeLists.Header
import Silmaril.Proofs.Dwarf.Location.ByteLists.Entries
import Silmaril.Dwarf.Wire.Thms

public section

namespace Silmaril.Proofs.Dwarf.Location.RangeLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.RangeLists
open Wire (Cursor)
open ByteLists (seq_ok fixed_ok pure_ok field_ok)

private theorem leb_ok (c r : Cursor) (x : Nat) :
    unsigned c = .ok (x, r) ↔ Location.ByteLists.lebDigits c x r := by
  rw [unsigned, field_ok, Wire.uleb_iff]; rfl

private theorem indexed_ok (ctx : Context) (c r : Cursor) (x : Nat) :
    ctx.indexed c = .ok (x, r) ↔ indexedDigits ctx c x r := by
  unfold Context.indexed indexedDigits
  simp only [seq_ok, leb_ok]
  apply exists_congr
  intro i
  cases ctx.addr i <;> simp only [test_ok, seq_ok, thrown, pure_ok] <;> simp <;> grind

private theorem relative_ok (base : Option Nat) (x y : Nat) (c r : Cursor) (row : Entry) :
    relative base x y c = .ok (row, r) ↔ Relative base x y row ∧ c = r := by
  cases base <;> simp [relative, Relative, pure_ok, thrown]

theorem record_iff (ctx : Context) (base : Option Nat) (c r : Cursor) (row : Entry) :
    readEntry ctx .ranges base c = .ok (row, r) ↔ RecordBytes ctx base c row r := by
  have nz : ctx.size.modulus - 1 ≠ 0 := by cases ctx.size <;> decide
  cases hv : ctx.version with
  | v4 =>
    simp [readEntry, RecordBytes, hv, seq_ok, fixed_ok, pure_ok, test_ok, relative_ok,
      PairFields, Legacy]
    grind
  | v5 =>
    simp only [readEntry, RecordBytes, hv, reduceCtorEq, beq_iff_eq, ↓reduceIte, seq_ok, fixed_ok]
    apply exists_congr; intro tag
    apply exists_congr; intro m
    apply and_congr_right; intro _
    have diff : (ListKind.ranges == ListKind.locations) = false := rfl
    simp only [diff, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold Operands
    split <;> (try split) <;>
      simp only [PairFields, seq_ok, fixed_ok, pure_ok, relative_ok, leb_ok, indexed_ok, thrown] <;>
      grind

private theorem fixed_end {n x : Nat} {c r : Cursor} (h : Location.ByteLists.fixedDigits n c x r) :
    r.data = c.data ∧ r.limit = c.limit ∧ r.pos = c.pos + n := by
  obtain ⟨_, ⟨_, _, _, rest⟩, _⟩ := h
  exact rest

private theorem leb_end {x : Nat} {c r : Cursor} (h : Location.ByteLists.lebDigits c x r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos ≤ r.pos := by
  obtain ⟨_, _, ⟨_, _, hd, hl, hp⟩, _⟩ := h
  exact ⟨hd, hl, by omega⟩

theorem record_moves {ctx : Context} {b : Option Nat} {c r : Cursor} {row : Entry}
    (h : RecordBytes ctx b c row r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos < r.pos := by
  have pos : 0 < ctx.size.bytes := by cases ctx.size <;> decide
  unfold RecordBytes at h
  split at h
  · grind [PairFields, → fixed_end]
  · obtain ⟨tag, m, code, args⟩ := h
    unfold Operands at args
    split at args <;> grind [PairFields, indexedDigits, → fixed_end, → leb_end]

theorem encoded_moves {ctx : Context} {b : Option Nat} {c r : Cursor} {rs : List Span}
    (h : Encoded ctx b c rs r) :
    r.data = c.data ∧ r.limit = c.limit ∧ c.pos < r.pos := by
  induction h <;> grind [→ record_moves]

end Silmaril.Proofs.Dwarf.Location.RangeLists
