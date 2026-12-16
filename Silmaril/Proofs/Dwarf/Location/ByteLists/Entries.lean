module

public import Silmaril.Dwarf.Location.ByteLists.Entries.Defs
import Silmaril.Dwarf.Wire.Thms

public section

namespace Silmaril.Proofs.Dwarf.Location.ByteLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.ByteLists
open Wire (Cursor)

theorem seq_ok {α β : Type} {read : DecodeM α} {next : α → DecodeM β}
    {c : Cursor} {out : β × Cursor} :
    (read >>= next) c = .ok out ↔ ∃ a r, read c = .ok (a, r) ∧ next a r = .ok out := by
  unfold bind StateT.instMonad StateT.bind
  cases h : read c with
  | error e => simp [bind, Except.bind, h]
  | ok p => cases p; simp [bind, Except.bind, h, and_assoc]

theorem pure_ok {α : Type} (x y : α) (c r : Cursor) :
    (pure x : DecodeM α) c = .ok (y, r) ↔ y = x ∧ c = r := by
  change Except.ok (x, c) = Except.ok (y, r) ↔ _
  simp [eq_comm]

theorem field_ok {α : Type} (reader : Wire.Reader α) (c r : Cursor) (x : α) :
    field reader c = .ok (x, r) ↔ reader c = .ok (x, r) := by
  unfold field; cases reader c <;> simp [Except.mapError]

theorem fixed_ok (n : Nat) (c r : Cursor) (x : Nat) :
    fixed n c = .ok (x, r) ↔ fixedDigits n c x r := by
  rw [fixed, field_ok, Wire.uint_iff]; rfl

private theorem leb_ok (c r : Cursor) (x : Nat) :
    unsigned c = .ok (x, r) ↔ lebDigits c x r := by
  rw [unsigned, field_ok, Wire.uleb_iff]; rfl

private theorem block_ok (len : DecodeM Nat) (c block r : Cursor) :
    readBlock len c = .ok (block, r) ↔
      ∃ n m, len c = .ok (n, m) ∧ Wire.Partition m block r n := by
  simp only [readBlock, seq_ok, field_ok, Wire.take_iff]

private theorem throw_ne {α : Type} (err : DecodeError) (c : Cursor) (out : α × Cursor) :
    (throw err : DecodeM α) c ≠ .ok out := by intro h; cases h

private theorem operands_ok (s : Size) (tag : Nat) (c r : Cursor) (row : Record) :
    readOperands s tag c = .ok (row, r) ↔ Operands s c row r tag := by
  unfold readOperands Operands
  split <;>
    simp only [readBase, readBounded, BaseField, BoundedFields, Counted, seq_ok,
      pure_ok, block_ok, fixed_ok, leb_ok, throw_ne] <;> simp [exists_and_left] <;> grind

private theorem legacy_ok (s : Size) (a b : Nat) (c r : Cursor) (row : Record) :
    readLegacy s a b c = .ok (row, r) ↔ Legacy s a b c row r := by
  have nz : s.modulus - 1 ≠ 0 := by cases s <;> decide
  unfold readLegacy Legacy
  split
  · simp [pure_ok]; grind
  · split
    · simp [pure_ok]; grind
    · simp only [seq_ok, pure_ok, block_ok, fixed_ok, Counted]; simp; grind

theorem record_iff (v : Version) (s : Size) (c r : Cursor) (row : Record) :
    readRecord v s c = .ok (row, r) ↔ RecordBytes v s c row r := by
  cases v <;> simp [readRecord, RecordBytes, seq_ok, legacy_ok, operands_ok,
    fixed_ok, exists_and_left]

end Silmaril.Proofs.Dwarf.Location.ByteLists
