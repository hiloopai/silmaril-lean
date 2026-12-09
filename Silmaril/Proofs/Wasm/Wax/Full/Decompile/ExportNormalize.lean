module

public import Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.ExportOrder.Thms

@[expose] public section

/-! # Proofs: explicit export-order normalization -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportNormalize

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.ExportOrder
open Silmaril.Wasm.Wax.Full.Decompile.ExportNormalize

theorem eq_iff (m₁ m₂ : Wasm.Module) :
    m₁ = m₂ ↔ SameExceptExports m₁ m₂ ∧ m₁.exports = m₂.exports := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, he⟩
    cases m₁
    cases m₂
    simp only [SameExceptExports, Wasm.Module.mk.injEq] at h he ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, he⟩

/-- Grouping by targets keeps, for each target, the exports of that target in their order. -/
theorem blocks_filter {α β : Type} [DecidableEq β] (key : α → β) (T : List β) (E : List α)
    (hT : T.Nodup) (hE : ∀ e ∈ E, key e ∈ T) (x : β) :
    (T.flatMap fun y => E.filter fun a => key a == y).filter (fun a => key a == x) =
      E.filter fun a => key a == x := by
  have hblk : ∀ y, (E.filter fun a => key a == y).filter (fun a => key a == x) =
      if y = x then E.filter (fun a => key a == x) else [] := by
    intro y
    rw [List.filter_filter]
    split
    · subst y
      congr 1
      funext a
      simp
    · rw [List.filter_eq_nil_iff]
      intro a _ h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact absurd (h.2.symm.trans h.1) ‹_›
  rw [List.filter_flatMap]
  simp only [hblk]
  by_cases hx : x ∈ T
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
    have hn := hT
    rw [List.nodup_append, List.nodup_cons] at hn
    have h1 : x ∉ l₁ := fun h => hn.2.2 x h x (List.mem_cons_self) rfl
    have h2 : x ∉ l₂ := hn.2.1.1
    rw [List.flatMap_append, List.flatMap_cons]
    have hz : ∀ l : List β, x ∉ l →
        (l.flatMap fun y => if y = x then E.filter (fun a => key a == x) else []) = [] := by
      intro l hl
      rw [List.flatMap_eq_nil_iff]
      intro y hy
      have hne : y ≠ x := fun h => hl (h ▸ hy)
      simp [hne]
    rw [hz l₁ h1, hz l₂ h2]
    simp
  · have hz : (T.flatMap fun y => if y = x then E.filter (fun a => key a == x) else []) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro y hy
      have hne : y ≠ x := fun h => hx (h ▸ hy)
      simp [hne]
    rw [hz, eq_comm, List.filter_eq_nil_iff]
    intro a ha h
    exact hx (beq_iff_eq.mp h ▸ hE a ha)

theorem withFieldOrderExports_filter (m : Wasm.Module) (hT : (fieldTargets m).Nodup)
    (hE : ∀ e ∈ m.exports, e.index ∈ fieldTargets m) (x : ExternIdx) :
    (withFieldOrderExports m).exports.filter (fun e => e.index == x) =
      m.exports.filter fun e => e.index == x :=
  blocks_filter Export.index (fieldTargets m) m.exports hT hE x

theorem decompile_of_pipeline {m w : Wasm.Module} (h : RoundTrip.pipeline m = .ok w) :
    ∃ d, Convert.decompile m = .ok d := by
  unfold RoundTrip.pipeline RoundTrip.sourcePrefix at h
  rcases hd : Convert.decompile m with e | d
  · simp [hd, Except.mapError, bind, Except.bind] at h
  · exact ⟨d, rfl⟩

theorem withFieldOrderExports_idem (m : Wasm.Module) (hT : (fieldTargets m).Nodup) :
    withFieldOrderExports (withFieldOrderExports m) = withFieldOrderExports m :=
  (withFieldOrderExports_eq_self_iff _).mpr (withFieldOrderExports_inFieldOrder m hT)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ExportNormalize
