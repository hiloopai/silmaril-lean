module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreSuper.Defs

public section

/-! # Core supertype matching, declaratively: checker proofs -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CoreSuper

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem fieldSub_iff {E : TypeEnv} {f g : BFieldType} :
    fieldSub E f g = true ↔ FieldSubOk E f g := by
  rcases f with ⟨fm, ft⟩; rcases g with ⟨gm, gt⟩
  unfold fieldSub FieldSubOk
  cases ft <;> cases gt <;> cases fm <;> cases gm <;> simp

/-- Pointwise `all` over a `zip` of equal-length lists. -/
theorem zip_all_iff {α : Type} {r : α → α → Bool} :
    ∀ {xs ys : List α}, xs.length = ys.length →
      ((xs.zip ys).all (fun (a, b) => r a b) = true ↔
        ∀ i (h₁ : i < xs.length) (h₂ : i < ys.length), r xs[i] ys[i] = true)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, zip_all_iff h]
    constructor
    · rintro ⟨h0, hr⟩ i h₁ h₂
      cases i with
      | zero => simpa using h0
      | succ i => simpa using hr i (by simp at h₁; omega) (by simp at h₂; omega)
    · intro hr
      refine ⟨?_, fun i h₁ h₂ => ?_⟩
      · have := hr 0 (by simp) (by simp); simpa using this
      · have := hr (i + 1) (by simp; omega) (by simp; omega)
        simpa only [List.getElem_cons_succ] using this

theorem coreSuperOk_iff {E : TypeEnv} {s t : BSubType} :
    coreSuperOk E s t = true ↔ CoreSuperOk E s t := by
  unfold coreSuperOk CoreSuperOk
  rcases s with ⟨st, _, _, _, _⟩; rcases t with ⟨tt, _, _, _, _⟩
  cases st <;> cases tt <;> simp only [Bool.false_eq_true]
  case func.func f g =>
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨hp, hr⟩, hpa⟩, hra⟩
      exact ⟨⟨hp, (zip_all_iff hp.symm).mp hpa |> fun h i h₁ h₂ => h i h₂ h₁⟩,
        ⟨hr, (zip_all_iff hr).mp hra⟩⟩
    · rintro ⟨⟨hp, hpa⟩, ⟨hr, hra⟩⟩
      exact ⟨⟨⟨hp, hr⟩, (zip_all_iff hp.symm).mpr fun i h₁ h₂ => hpa i h₂ h₁⟩,
        (zip_all_iff hr).mpr hra⟩
  case struct.struct fs gs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨hw, ha⟩
      refine ⟨hw, fun i h => ?_⟩
      have := ha i h
      rw [getElem!_pos fs i (by omega), getElem!_pos gs i h] at this
      exact fieldSub_iff.mp this
    · rintro ⟨hw, ha⟩
      refine ⟨hw, fun i h => ?_⟩
      rw [getElem!_pos fs i (by omega), getElem!_pos gs i h]
      exact fieldSub_iff.mpr (ha i h)
  case array.array f g => exact fieldSub_iff

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.CoreSuper
