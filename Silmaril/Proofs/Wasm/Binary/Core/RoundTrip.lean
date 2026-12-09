module

public import Silmaril.Wasm.Binary.Core.RoundTrip.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

public section

namespace Silmaril.Proofs.Wasm.Binary.Core.RoundTrip

open Silmaril.Wasm Silmaril.Wasm.Binary.Core

theorem liftBytes_eq_some_iff {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {bs : List UInt8} : liftBytes P b = some bs ↔
      ∃ w w', decode? b = some w ∧ P w = .ok w' ∧ Binaryen.Exe.encodeModule? w' = .ok bs := by
  unfold liftBytes
  cases hd : decode? b with
  | none => simp
  | some w =>
    cases hp : P w with
    | error e => simp [hp, Except.toOption]
    | ok w' => cases he : Binaryen.Exe.encodeModule? w' <;> simp [hp, he, Except.toOption]

theorem liftBytes_exact {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {w : Wasm.Module} (hd : decode? b = some w) (hp : P w = .ok w) :
    liftBytes P b = canonical? b := by
  unfold liftBytes canonical?
  simp [hd, hp, Except.toOption]

theorem liftBytes_decode? {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {bs : List UInt8} {w w' : Wasm.Module} (h : liftBytes P b = some bs) (hd : decode? b = some w)
    (hp : P w = .ok w') (hmax : WithinLocalsLimit w') : decode? ⟨bs.toArray⟩ = some w' := by
  obtain ⟨w₁, w₁', hd₁, hp₁, he⟩ := liftBytes_eq_some_iff.mp h
  rw [hd] at hd₁; cases hd₁
  rw [hp] at hp₁; cases hp₁
  exact decode?_encodeModule? he hmax

theorem liftBytes_fixed {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {bs : List UInt8} {w w' : Wasm.Module} (h : liftBytes P b = some bs) (hd : decode? b = some w)
    (hp : P w = .ok w') (hmax : WithinLocalsLimit w') (hp' : P w' = .ok w') :
    liftBytes P ⟨bs.toArray⟩ = some bs := by
  have hd' := liftBytes_decode? h hd hp hmax
  rw [liftBytes_exact hd' hp']
  obtain ⟨w₁, w₁', hd₁, hp₁, he⟩ := liftBytes_eq_some_iff.mp h
  rw [hd] at hd₁; cases hd₁
  rw [hp] at hp₁; cases hp₁
  exact canonical?_canonical? he hmax

theorem liftBytes_eq_input_iff {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {w : Wasm.Module} (hd : decode? b = some w) (hp : P w = .ok w) :
    liftBytes P b = some b.data.toList ↔ canonical? b = some b.data.toList := by
  rw [liftBytes_exact hd hp]

end Silmaril.Proofs.Wasm.Binary.Core.RoundTrip
