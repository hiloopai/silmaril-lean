module

public import Silmaril.Dwarf.Location.RangeLists.Boundary.Defs
import Silmaril.Proofs.Dwarf.Location.RangeLists.Directory
import Silmaril.Proofs.Dwarf.Location.RangeLists.Header
import Silmaril.Proofs.Dwarf.Location.RangeLists.Grammar
import Silmaril.Proofs.Dwarf.Location.ByteLists.Grammar
import Silmaril.Proofs.Dwarf.Location.Pieces.Values

public section

namespace Silmaril.Proofs.Dwarf.Location.RangeLists

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.RangeLists
open Wire (Cursor)
open Pieces (bind_ok)

private theorem end_iff (s : Input) (kind : ListKind) (c r : Cursor) :
    endAt s kind c = .ok r ↔ Complete s kind c r := by
  cases kind <;>
    simp only [endAt, Complete, bind_ok, Prod.exists, pure, Except.pure, Except.ok.injEq,
      readSpans_iff, ByteLists.readList_iff] <;> simp

private theorem guard_iff (p : Prop) [Decidable p] (rest : Except DecodeError Unit) :
    (if p then rest else throw DecodeError.badIndex) = .ok () ↔ p ∧ rest = .ok () := by
  split <;> simp_all

private theorem starts_iff (s : Input) (kind : ListKind) (d : Directory) (xs : List Nat) :
    checkStarts s kind d xs = .ok () ↔
      ∀ i ∈ xs, ∃ c r, At d.payload i c ∧ Complete s kind c r ∧
        ∀ j ∈ d.starts, j ≤ i ∨ r.pos ≤ j := by
  induction xs with
  | nil => simp [checkStarts]
  | cons i is ih =>
    simp only [checkStarts, bind_ok, seek_iff, end_iff, guard_iff, List.all_eq_true,
      decide_eq_true_eq, List.forall_mem_cons, ih]
    grind

theorem lookup_iff (s : Input) (kind : ListKind) (ref : ListRef) (d : Directory) :
    lookup s kind ref = .ok d ↔ Boundary s kind ref d := by
  simp only [lookup, bind_ok, directory_iff, Boundary]
  constructor
  · rintro ⟨dir, decl, h⟩
    split at h
    · cases h
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, ok, rfl⟩ := h
    exact ⟨decl, by grind, (starts_iff ..).mp ok⟩
  · rintro ⟨decl, mem, sep⟩
    refine ⟨d, decl, ?_⟩
    have check := (starts_iff s kind d d.starts).mpr sep
    simp [mem, check, bind, Except.bind, pure, Except.pure]

theorem no_interior {s : Input} {kind : ListKind} {ref : ListRef} {d : Directory}
    (h : Boundary s kind ref d) {c r : Cursor} (mem : c.pos ∈ d.starts)
    (atStart : At d.payload c.pos c) (list : Complete s kind c r) :
    d.target.pos ≤ c.pos ∨ r.pos ≤ d.target.pos := by
  obtain ⟨c', r', start, enc, sep⟩ := h.2.2 _ mem
  have eq := ((seek_iff ..).mpr start).symm.trans ((seek_iff ..).mpr atStart)
  cases Except.ok.inj eq
  have same := ((end_iff ..).mpr enc).symm.trans ((end_iff ..).mpr list)
  rw [Except.ok.inj same] at sep
  exact sep _ h.2.1

end Silmaril.Proofs.Dwarf.Location.RangeLists
