module

public import Silmaril.Wasm.Binary.Core.Canonical.Defs
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeSound

/-! # Laws of canonical binaries

* `decode?_encodeModule?`: **read-back of the certified encoder.** The decoder returns the
  module the encoder was given (within the decoder's locals limit). This is a genuine run of the
  decoder on the encoder's bytes, not a comparison of outputs.
* `encodeModule?_injective`: equal encoder outputs come from equal modules.
* `canonical?_of_encodes`: every binary that encodes `m` (custom sections, LEB128 widths and
  optional encoding forms notwithstanding) has the canonical form `encodeModule? m`; the
  canonical form depends on the module only.
* `canonical?_canonical?`, `canonical?_idem`: canonical binaries are fixed points.
* `canonical?_eq_iff`: two binaries have the same canonical form exactly when they decode to
  the same module.
-/

@[expose] public section

namespace Silmaril.Wasm.Binary.Core

open Silmaril.Wasm

theorem toArray_data (bs : List UInt8) : (⟨bs.toArray⟩ : ByteArray).data.toList = bs := by simp

/-- **Read-back of the certified encoder.** -/
theorem decode?_encodeModule? {m : Wasm.Module} {bs : List UInt8}
    (h : Binaryen.Exe.encodeModule? m = .ok bs) (hmax : WithinLocalsLimit m) :
    decode? ⟨bs.toArray⟩ = some m :=
  decode?_complete (by rw [toArray_data]; exact Binaryen.Exe.encodeModule?_sound h) hmax

theorem encodeModule?_injective {m₁ m₂ : Wasm.Module} {bs : List UInt8}
    (h₁ : Binaryen.Exe.encodeModule? m₁ = .ok bs) (h₂ : Binaryen.Exe.encodeModule? m₂ = .ok bs) :
    m₁ = m₂ :=
  functional (Binaryen.Exe.encodeModule?_sound h₁) (Binaryen.Exe.encodeModule?_sound h₂)

theorem toOption_eq_some_iff {ε α : Type} {x : Except ε α} {a : α} :
    x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

theorem canonical?_eq_some_iff {b : ByteArray} {bs : List UInt8} :
    canonical? b = some bs ↔ ∃ m, decode? b = some m ∧ Binaryen.Exe.encodeModule? m = .ok bs := by
  unfold canonical?
  cases decode? b <;> simp [toOption_eq_some_iff]

/-- The canonical form of a binary depends only on the module it encodes. -/
theorem canonical?_of_encodes {b : ByteArray} {m : Wasm.Module} {bs : List UInt8}
    (h : Encodes b.data.toList m) (hmax : WithinLocalsLimit m)
    (he : Binaryen.Exe.encodeModule? m = .ok bs) : canonical? b = some bs :=
  canonical?_eq_some_iff.mpr ⟨m, decode?_complete h hmax, he⟩

/-- Canonical binaries are fixed points of `canonical?`. -/
theorem canonical?_canonical? {m : Wasm.Module} {bs : List UInt8}
    (he : Binaryen.Exe.encodeModule? m = .ok bs) (hmax : WithinLocalsLimit m) :
    canonical? ⟨bs.toArray⟩ = some bs :=
  canonical?_eq_some_iff.mpr ⟨m, decode?_encodeModule? he hmax, he⟩

/-- `canonical?` is idempotent. -/
theorem canonical?_idem {b : ByteArray} {bs : List UInt8} (h : canonical? b = some bs) :
    canonical? ⟨bs.toArray⟩ = some bs := by
  obtain ⟨m, d, e⟩ := canonical?_eq_some_iff.mp h
  exact canonical?_canonical? e (decode?_withinLocalsLimit d)

/-- Equal canonical forms exactly for equal decoded modules. -/
theorem canonical?_eq_iff {b₁ b₂ : ByteArray} {c₁ c₂ : List UInt8}
    (h₁ : canonical? b₁ = some c₁) (h₂ : canonical? b₂ = some c₂) :
    c₁ = c₂ ↔ decode? b₁ = decode? b₂ := by
  obtain ⟨m₁, d₁, e₁⟩ := canonical?_eq_some_iff.mp h₁
  obtain ⟨m₂, d₂, e₂⟩ := canonical?_eq_some_iff.mp h₂
  rw [d₁, d₂, Option.some.injEq]
  exact ⟨fun h => encodeModule?_injective e₁ (h ▸ e₂), fun h => by
    subst h; exact Except.ok.inj (e₁.symm.trans e₂)⟩

end Silmaril.Wasm.Binary.Core
