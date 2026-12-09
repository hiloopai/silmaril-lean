module

public import Silmaril.Wasm.Wax.Compile.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.CoreFragment.Codec

open Silmaril.Wasm Silmaril.Wasm.Wax Silmaril.Wasm.Binary.Core

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem lowerValid_ok {m : Wax.Module} {w : Wasm.Module} (h : lowerValid m = .ok w) :
    lower m = .ok w ∧ Validation.ModuleValid w := by
  unfold lowerValid at h
  obtain ⟨w', hw', h⟩ := except_bind_ok h
  cases hv : Validation.validate? w' with
  | none => simp [hv] at h
  | some _ =>
    simp only [hv] at h
    cases h
    exact ⟨hw', Validation.validate_sound (by simp [hv])⟩

theorem toWasm_encodes {m : Wax.Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w bs, lowerValid m = .ok w ∧ Binaryen.Exe.encodeModule? w = .ok bs ∧ b = ⟨bs.toArray⟩ := by
  unfold toWasm at h
  obtain ⟨w, hw, h⟩ := except_bind_ok h
  unfold encodeLowered at h
  obtain ⟨bs, hbs, h⟩ := except_bind_ok h
  exact ⟨w, bs, hw, hbs, (Except.ok.inj h).symm⟩

theorem toWasm_profile {m : Wax.Module} {b : ByteArray} (h : toWasm m = .ok b) :
    ∃ w, lowerValid m = .ok w ∧ Validation.ModuleValid w ∧ Encodes b.data.toList w := by
  obtain ⟨w, bs, hw, hbs, rfl⟩ := toWasm_encodes h
  refine ⟨w, hw, (lowerValid_ok hw).2, ?_⟩
  rw [toArray_data]
  exact Binaryen.Exe.encodeModule?_sound hbs

theorem encodes_of {m : Wax.Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lowerValid m = .ok w) : Encodes b.data.toList w := by
  obtain ⟨w', hw', -, he⟩ := toWasm_profile h
  rw [hw] at hw'
  cases hw'
  exact he

theorem toWasm_decode? {m : Wax.Module} {b : ByteArray} {w : Wasm.Module} (h : toWasm m = .ok b)
    (hw : lowerValid m = .ok w) : (decode? b = some w ↔ WithinLocalsLimit w) ∧
      (decode? b = none ↔ ¬ WithinLocalsLimit w) :=
  decode?_of_encodes (encodes_of h hw)

theorem toWasm_canonical? {m : Wax.Module} {b : ByteArray} {w : Wasm.Module}
    (h : toWasm m = .ok b) (hw : lowerValid m = .ok w) (hmax : WithinLocalsLimit w) :
    canonical? b = some b.data.toList := by
  obtain ⟨w', bs, hw', hbs, rfl⟩ := toWasm_encodes h
  rw [hw] at hw'
  cases hw'
  simpa using canonical?_canonical? hbs hmax

theorem toWasm_conforms_iff {m : Wax.Module} {b : ByteArray} {w : Wasm.Module}
    (h : toWasm m = .ok b) (hw : lowerValid m = .ok w) (hmax : WithinLocalsLimit w)
    (r : ByteArray) : decode? r = decode? b ↔ Encodes r.data.toList w := by
  rw [((toWasm_decode? h hw).1).mpr hmax]
  exact decode?_eq_some_iff hmax

end Silmaril.Proofs.Wasm.Wax.CoreFragment.Codec
