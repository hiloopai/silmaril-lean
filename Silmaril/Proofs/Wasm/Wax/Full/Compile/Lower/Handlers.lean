module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Handlers.Defs

public section

/-! # Handlers lowering: fresh labels -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Handlers

open Silmaril.Wasm.Wax.Full.Lower.Handlers

theorem pickFresh_not_mem {used : List String} {base n : String} :
    ∀ {fuel k : Nat}, pickFresh used base fuel k = some n → n ∉ used
  | 0, _, h => by simp [pickFresh] at h
  | fuel + 1, k, h => by
    simp only [pickFresh] at h
    split at h
    · exact pickFresh_not_mem h
    · cases h; assumption

theorem freshArms_spec {base : Nat → String} :
    ∀ {n i : Nat} {used names used' : List String},
      freshArms base used i n = some (names, used') →
      names.length = n ∧ used' = names.reverse ++ used ∧ names.Nodup ∧ ∀ x ∈ names, x ∉ used
  | 0, _, used, names, used', h => by
    simp [freshArms] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, i, used, names, used', h => by
    simp only [freshArms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨name, hp, ⟨rest, u⟩, hr, hret⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hfresh := pickFresh_not_mem hp
    obtain ⟨hl, hu, hnd, hdis⟩ := freshArms_spec hr
    refine ⟨by simp [hl], by simp [hu], ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨fun hm => hdis name hm (by simp), hnd⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hfresh
      · exact fun hm => hdis x hx (by simp [hm])

/-- The labels a structured `try` introduces are distinct and avoid `avoid`. -/
theorem freshTryLabels_fresh {avoid : List String} {n : Nat} {arms : List String}
    {join : String} (h : freshTryLabels avoid n = some (arms, join)) :
    arms.length = n ∧ (join :: arms).Nodup ∧ ∀ x ∈ join :: arms, x ∉ avoid := by
  simp only [freshTryLabels, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨names, used⟩, ha, j, hj, hret⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl⟩ := hret
  obtain ⟨hl, rfl, hnd, hdis⟩ := freshArms_spec ha
  have hj' := pickFresh_not_mem hj
  refine ⟨hl, List.nodup_cons.2 ⟨fun hm => hj' (by simp [hm]), hnd⟩, ?_⟩
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact fun hm => hj' (by simp [hm])
  · exact hdis x hx

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Handlers
