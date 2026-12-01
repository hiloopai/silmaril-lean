module

public import Silmaril.Formats.FileSpan.Defs

public section

namespace Silmaril.Proofs.Formats.FileSpan

open Silmaril.Formats.FileSpan

universe u

-- Theorems that do not need DecidableEq (SameFile is Prop, no instance needed).
variable {FileId : Type u}

theorem overlaps_comm {a b : Silmaril.Formats.FileSpan.FileSpan FileId} :
    a.Overlaps b ↔ b.Overlaps a := by
  simp only [FileSpan.Overlaps, FileSpan.SameFile]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    calc Nat.max b.span.start a.span.start
        = Nat.max a.span.start b.span.start := Nat.max_comm _ _
      _ < Nat.min a.span.stop b.span.stop   := h2
      _ = Nat.min b.span.stop a.span.stop   := (Nat.min_comm _ _).symm
  · rintro ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    calc Nat.max a.span.start b.span.start
        = Nat.max b.span.start a.span.start := Nat.max_comm _ _
      _ < Nat.min b.span.stop a.span.stop   := h2
      _ = Nat.min a.span.stop b.span.stop   := (Nat.min_comm _ _).symm

theorem within_refl (a : Silmaril.Formats.FileSpan.FileSpan FileId) : a.Within a :=
  ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩

theorem within_trans {a b c : Silmaril.Formats.FileSpan.FileSpan FileId}
    (hab : a.Within b) (hbc : b.Within c) : a.Within c :=
  ⟨hab.1.trans hbc.1, Nat.le_trans hbc.2.1 hab.2.1, Nat.le_trans hab.2.2 hbc.2.2⟩

/-- An empty span does not overlap any span: the intersection of `[pos, pos)`
with any interval has zero width, so max(pos, b.start) >= pos >= min(pos, b.stop). -/
theorem empty_not_overlaps (file : FileId) (pos : Nat)
    (b : Silmaril.Formats.FileSpan.FileSpan FileId) :
    ¬ (FileSpan.empty file pos).Overlaps b := by
  intro ⟨_, h⟩
  simp only [FileSpan.empty, Span.Absolute.stop, Nat.add_zero] at h
  -- h : Nat.max pos b.span.start < Nat.min pos (b.span.start + b.span.length)
  -- Nat.min pos .. ≤ pos ≤ Nat.max pos b.span.start, contradicting h.
  exact absurd
    (Nat.lt_of_lt_of_le h (Nat.min_le_left pos _))
    (Nat.not_lt.mpr (Nat.le_max_left pos _))

/-- Adjacent spans in the same file do not overlap. -/
theorem adjacent_not_overlaps {a b : Silmaril.Formats.FileSpan.FileSpan FileId}
    (hadj : a.Adjacent b) : ¬ a.Overlaps b := by
  obtain ⟨_, hadj⟩ := hadj
  intro ⟨_, h⟩
  simp only [Span.Absolute.stop] at h
  rcases hadj with hh | hh
  · -- a.span.start + a.span.length = b.span.start
    simp only [Span.Absolute.stop] at hh
    -- h : max(a.start, b.start) < min(a.start+a.len, b.start+b.len)
    -- hh : a.start + a.len = b.start
    -- Chain: b.start ≤ max < min ≤ a.start+a.len = b.start
    have h1 := Nat.lt_of_le_of_lt (Nat.le_max_right a.span.start b.span.start) h
    have h2 := Nat.lt_of_lt_of_le h1
                 (Nat.min_le_left (a.span.start + a.span.length) (b.span.start + b.span.length))
    omega
  · -- b.span.start + b.span.length = a.span.start
    simp only [Span.Absolute.stop] at hh
    -- Chain: a.start ≤ max < min ≤ b.start+b.len = a.start
    have h1 := Nat.lt_of_le_of_lt (Nat.le_max_left a.span.start b.span.start) h
    have h2 := Nat.lt_of_lt_of_le h1
                 (Nat.min_le_right (a.span.start + a.span.length) (b.span.start + b.span.length))
    omega

-- Hull theorems need DecidableEq for the multi-file check.
variable [DecidableEq FileId]

theorem hull_nil : hull ([] : List (Silmaril.Formats.FileSpan.FileSpan FileId)) = none := rfl

theorem hull_singleton (s : Silmaril.Formats.FileSpan.FileSpan FileId) :
    hull [s] = some ⟨s.file, ⟨s.span.start, s.span.stop - s.span.start⟩⟩ := by
  simp [hull]

end Silmaril.Proofs.Formats.FileSpan
