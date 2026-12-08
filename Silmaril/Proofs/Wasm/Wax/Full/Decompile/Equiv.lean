module

public import Silmaril.Wasm.Wax.Full.Decompile.Equiv.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRoundTrip.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreePipeline.Thms

/-! # Proofs: source equivalence, injectivity and images from round trips

See `Silmaril.Wasm.Wax.Full.Decompile.Equiv.Thms` for the statements. Everything here follows
from `RoundTripOn` alone, by unfolding it once.
-/

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Equiv

open Silmaril.Wasm.Wax.Full.Decompile.Equiv

variable {α β ε ε' : Type} {back : β → Except ε α} {forth : α → Except ε' β} {K : β → Prop}

theorem image (h : RoundTripOn back forth K) {b : β} (hb : K b) : ∃ a, forth a = .ok b := by
  obtain ⟨a, -, ha⟩ := h b hb
  exact ⟨a, ha⟩

theorem back_ok (h : RoundTripOn back forth K) {b : β} (hb : K b) : ∃ a, back b = .ok a := by
  obtain ⟨a, ha, -⟩ := h b hb
  exact ⟨a, ha⟩

theorem back_injOn (h : RoundTripOn back forth K) {b b' : β} (hb : K b) (hb' : K b')
    (he : back b = back b') : b = b' := by
  obtain ⟨a, ha, hfa⟩ := h b hb
  obtain ⟨a', ha', hfa'⟩ := h b' hb'
  rw [ha, ha'] at he
  cases he
  rw [hfa] at hfa'
  cases hfa'
  rfl

theorem sameOutput_refl {a : α} {b : β} (ha : forth a = .ok b) : SameOutput forth a a :=
  ⟨b, ha, ha⟩

theorem sameOutput_symm {a a' : α} (h : SameOutput forth a a') : SameOutput forth a' a := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨b, h2, h1⟩

theorem sameOutput_trans {a a' a'' : α} (h₁ : SameOutput forth a a')
    (h₂ : SameOutput forth a' a'') : SameOutput forth a a'' := by
  obtain ⟨b, h1, h2⟩ := h₁
  obtain ⟨b', h2', h3⟩ := h₂
  rw [h2] at h2'
  cases h2'
  exact ⟨b, h1, h3⟩

theorem normal_sameOutput (h : RoundTripOn back forth K) {a : α} {b : β}
    (ha : forth a = .ok b) (hb : K b) :
    ∃ a₀, back b = .ok a₀ ∧ normal? back forth a = some a₀ ∧ SameOutput forth a a₀ ∧
      normal? back forth a₀ = some a₀ := by
  obtain ⟨a₀, h0, hf0⟩ := h b hb
  refine ⟨a₀, h0, ?_, ⟨b, ha, hf0⟩, ?_⟩
  · simp [normal?, ha, h0, Except.toOption]
  · simp [normal?, hf0, h0, Except.toOption]

theorem sameOutput_iff_normal (h : RoundTripOn back forth K) {a a' : α} {b b' : β}
    (ha : forth a = .ok b) (hb : K b) (ha' : forth a' = .ok b') (hb' : K b') :
    SameOutput forth a a' ↔ normal? back forth a = normal? back forth a' := by
  obtain ⟨a₀, h0, -⟩ := h b hb
  obtain ⟨a₀', h0', -⟩ := h b' hb'
  have n : normal? back forth a = some a₀ := by simp [normal?, ha, h0, Except.toOption]
  have n' : normal? back forth a' = some a₀' := by simp [normal?, ha', h0', Except.toOption]
  rw [n, n']
  constructor
  · rintro ⟨c, hc, hc'⟩
    rw [ha] at hc
    rw [ha'] at hc'
    cases hc
    cases hc'
    rw [h0] at h0'
    cases h0'
    rfl
  · intro he
    cases he
    have := back_injOn h hb hb' (by rw [h0, h0'])
    subst this
    exact ⟨b, ha, ha'⟩

theorem back_image_iff (h : RoundTripOn back forth K) (a : α) :
    (∃ b, K b ∧ back b = .ok a) ↔ (∃ b, K b ∧ forth a = .ok b ∧ back b = .ok a) := by
  constructor
  · rintro ⟨b, hb, hba⟩
    obtain ⟨a', ha', hfa'⟩ := h b hb
    rw [hba] at ha'
    cases ha'
    exact ⟨b, hb, hfa', hba⟩
  · rintro ⟨b, hb, -, hba⟩
    exact ⟨b, hb, hba⟩

theorem roundTripOn_or {K₁ K₂ : β → Prop} (h₁ : RoundTripOn back forth K₁)
    (h₂ : RoundTripOn back forth K₂) : RoundTripOn back forth (fun b => K₁ b ∨ K₂ b) := by
  rintro b (hb | hb)
  · exact h₁ b hb
  · exact h₂ b hb

theorem roundTripOn_mono {K₁ K₂ : β → Prop} (h : RoundTripOn back forth K₂)
    (hk : ∀ b, K₁ b → K₂ b) : RoundTripOn back forth K₁ :=
  fun b hb => h b (hk b hb)

/-! ## The production instances -/

open Silmaril.Wasm.Wax.Full.Decompile

theorem pipeline_ok {m m' : Silmaril.Wasm.Module} (h : RoundTrip.pipeline m = .ok m') :
    ∃ p, RoundTrip.sourcePrefix m = .ok p ∧ RoundTrip.compileCore p = .ok m' := by
  unfold RoundTrip.pipeline at h
  cases hs : RoundTrip.sourcePrefix m with
  | error e => rw [hs] at h; cases h
  | ok p => rw [hs] at h; exact ⟨p, rfl, h⟩

theorem roundTripOn_ctree (t : Silmaril.Wasm.IntType) :
    RoundTripOn RoundTrip.sourcePrefix RoundTrip.compileCore (ctreeClass t) := by
  rintro m ⟨c, hd, rfl⟩
  exact pipeline_ok (Param.pipeline_ctreeMod t c hd)

theorem roundTripOn_btree (t : Silmaril.Wasm.IntType) :
    RoundTripOn RoundTrip.sourcePrefix RoundTrip.compileCore (btreeClass t) := by
  rintro m ⟨e, hr, hd, rfl⟩
  exact pipeline_ok (Param.pipeline_bt t e hr hd)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Equiv
