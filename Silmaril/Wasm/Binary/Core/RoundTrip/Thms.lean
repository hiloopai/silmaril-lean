module

public import Silmaril.Wasm.Binary.Core.RoundTrip.Defs
public import Silmaril.Wasm.Binary.Core.Canonical.Thms
import Silmaril.Proofs.Wasm.Binary.Core.RoundTrip

/-! # Laws of byte-level round trips

For a module-level round trip `P` (decompile, render, parse and compile, for instance):

* `liftBytes_exact`: where `P` is exact on the decoded module (`P w = .ok w`), the byte round
  trip is the canonical form: `liftBytes P b = canonical? b`. The input bytes come back exactly
  when they were already canonical (`liftBytes_eq_input_iff`); otherwise exactly the erased fields
  of `Binary.Core.Encodes` change (custom sections including `name`, LEB128 widths, omitted
  sections, optional encoding forms).
* `liftBytes_decode?`: where `P` normalizes (`P w = .ok w'`), the output decodes to `w'`. State
  `w'` as an explicit function of `w` (local order, export order, tightened types, …) in the
  module-level theorem; this law then carries it to bytes.
* `liftBytes_fixed`: once `P` is exact on its own output, a second byte round trip is the
  identity on the first one's output.

Validity is not part of these laws: `decode?` does not validate, so validity of `w'` must come
from `P` (or a validation gate) and validity of `w` from the input stage.
-/

@[expose] public section

namespace Silmaril.Wasm.Binary.Core

open Silmaril.Wasm

theorem liftBytes_eq_some_iff {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {bs : List UInt8} : liftBytes P b = some bs ↔
      ∃ w w', decode? b = some w ∧ P w = .ok w' ∧ Binaryen.Exe.encodeModule? w' = .ok bs :=
  Proofs.Wasm.Binary.Core.RoundTrip.liftBytes_eq_some_iff

theorem liftBytes_exact {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {w : Wasm.Module} (hd : decode? b = some w) (hp : P w = .ok w) :
    liftBytes P b = canonical? b :=
  Proofs.Wasm.Binary.Core.RoundTrip.liftBytes_exact hd hp

theorem liftBytes_eq_input_iff {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {w : Wasm.Module} (hd : decode? b = some w) (hp : P w = .ok w) :
    liftBytes P b = some b.data.toList ↔ canonical? b = some b.data.toList :=
  Proofs.Wasm.Binary.Core.RoundTrip.liftBytes_eq_input_iff hd hp

theorem liftBytes_decode? {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {bs : List UInt8} {w w' : Wasm.Module} (h : liftBytes P b = some bs) (hd : decode? b = some w)
    (hp : P w = .ok w') (hmax : WithinLocalsLimit w') : decode? ⟨bs.toArray⟩ = some w' :=
  Proofs.Wasm.Binary.Core.RoundTrip.liftBytes_decode? h hd hp hmax

theorem liftBytes_fixed {ε : Type} {P : Wasm.Module → Except ε Wasm.Module} {b : ByteArray}
    {bs : List UInt8} {w w' : Wasm.Module} (h : liftBytes P b = some bs) (hd : decode? b = some w)
    (hp : P w = .ok w') (hmax : WithinLocalsLimit w') (hp' : P w' = .ok w') :
    liftBytes P ⟨bs.toArray⟩ = some bs :=
  Proofs.Wasm.Binary.Core.RoundTrip.liftBytes_fixed h hd hp hmax hp'

end Silmaril.Wasm.Binary.Core
