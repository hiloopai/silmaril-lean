module

public import Silmaril.Formats.Alphabets.Core.Defs
public import Silmaril.Formats.TextDecoder.Char.Thms
public import Silmaril.Formats.TextDecoder.Coverage.Thms
public import Silmaril.Formats.TextDecoder.String.Thms
public import Silmaril.Proofs.Formats.Alphabets.Core

/-! Proofs of the decoder-category laws in `Silmaril.Formats.Alphabets.Core.Thms`. -/

public section

namespace Silmaril.Proofs.Formats.Alphabets.Decoders

open Silmaril.Formats.Alphabets Silmaril.Formats.TextDecoder
open Silmaril.Proofs.Formats.Alphabets.Core

namespace Ordered

variable (A B : Ordered)

theorem covered_toPChar : covered A.toPChar.dec = {c | c ∈ A.symbols} := by
  ext c
  change (∃ i, some (A.get i) = some c) ↔ c ∈ A.symbols
  rw [Core.Ordered.mem_symbols_iff A]
  exact ⟨fun ⟨i, h⟩ => ⟨i, Option.some.inj h⟩, fun ⟨i, h⟩ => ⟨i, congrArg some h⟩⟩

theorem coversCodeRange_of_coversRange {lo hi : Nat} (h : A.coversRange lo hi = true) :
    CoversCodeRange A.toPChar.dec lo hi := by
  intro c hc
  rw [covered_toPChar A]
  have hm := List.all_eq_true.mp h c.toNat (List.mem_range'_1.mpr (by
    simp only [Set.mem_Icc] at hc; omega))
  have hv : c.toNat.isValidChar := toNat_mem_scalarValues c
  simpa [hv, Ordered.mem, List.contains_iff_mem] using hm

theorem not_coversCodeRange {lo hi : Nat} {c : Char} (hc : c.toNat ∈ Set.Icc lo hi)
    (hn : A.mem c = false) : ¬ CoversCodeRange A.toPChar.dec lo hi := by
  intro h
  have := h c hc
  rw [covered_toPChar A] at this
  simp [Ordered.mem] at hn
  exact hn this

theorem nonempty_hom_iff :
    Nonempty (A.toCharDecoder ⟶ B.toCharDecoder) ↔ ∀ c ∈ A.symbols, c ∈ B.symbols := by
  rw [Decoder.nonempty_hom_iff]
  constructor
  · intro h c hc
    obtain ⟨i, rfl⟩ := (Core.Ordered.mem_symbols_iff A).mp hc
    obtain ⟨j, hj⟩ := h ⟨i, rfl⟩
    have hj' : B.get j = A.get i := hj
    exact (Core.Ordered.mem_symbols_iff B).mpr ⟨j, hj'⟩
  · rintro h _ ⟨i, rfl⟩
    exact (Core.Ordered.mem_symbols_iff B).mp (h _ ((Core.Ordered.mem_symbols_iff A).mpr ⟨i, rfl⟩))

end Ordered

namespace Graphemic

variable (A : Graphemic)

/-- Concatenating the items of a list is spelling it. -/
theorem concat_get_eq_spell (l : List (Fin A.size)) : concat A.get l = A.spell l := by
  apply String.toList_inj.mp
  rw [Graphemic.spell, String.toList_ofList]
  induction l with
  | nil => exact toList_one
  | cons i l ih =>
    rw [show i :: l = [i] ++ l from rfl, concat_append, toList_mul, concat_singleton, ih,
      List.flatMap_append, List.flatMap_singleton]

end Graphemic

end Silmaril.Proofs.Formats.Alphabets.Decoders
