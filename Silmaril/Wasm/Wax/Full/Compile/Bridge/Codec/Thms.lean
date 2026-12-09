module

public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Binary.Core.CompactImportsDecodeSound
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Bridge.Codec

@[expose] public section

/-! # Wax full lowering, T7: the codec entry points in the specification's binary grammar

The statements use the binary grammar of `Binary.Core.Modules` (`Encodes`). Because the
Core decoder is exact on modules within its locals limit (`decode?_eq_some_iff'`, #7716 and
#7722), they are characterizations, not one-way checks:

* `encodeChecked_eq_ok`: the checked encoder succeeds exactly on target outputs with a
  representable payload whose Wax-writer bytes encode the payload's Core projection. With core framing these
  are bytes in `Encodes`. With compact-import framing they are bytes the compact-import
  decoder reads back; that decoder is sound, so they are in `CompactImports.Encodes`;
* `decodeTarget_eq_ok`: the decompiler entry succeeds exactly on bytes that encode a
  module within the locals limit, and returns that module's target embedding.

**What `Encodes` erases.** Custom sections (`name`, `metadata.code.*` for hints
and priorities, `target_features`, which the Wax writer emits from `Target.Metadata`), LEB128 widths (the Wax
writer's signed index writer gives a two-byte `u32` for indices in `[64, 128)`) and
omitted empty sections are not part of the Core module. Bytes that differ only in these
encode the same module. Framing is not erased: the compact import section (`Target.Encoding`)
is outside `Encodes`, and gets its own grammar. Proposal features, and `hinted` nodes in a
payload, never reach the writer here, because `encodeChecked` rejects them first
(`CodecError.nonRep`).
-/

namespace Silmaril.Wasm.Wax.Full.Bridge

/-- `moduleEq` is equality of Core modules. -/
theorem moduleEq_iff (m n : Wasm.Module) : moduleEq m n = true ↔ m = n :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Codec.moduleEq_iff m n

/-- **The checked encoder, characterized.** -/
theorem encodeChecked_eq_ok (o : Target.Output) (b : ByteArray) :
    encodeChecked o = .ok b ↔ ∃ m l, toCoreModule o.payload = .ok (m, l) ∧
      Full.Binary.outputBytes o = .ok b ∧
      match framing o.encoding with
      | .core => Binary.Core.Encodes b.data.toList m ∧ Binary.Core.WithinLocalsLimit m
      | .compactImports => Binary.Core.CompactImports.Decode.decodeModule b = .ok m :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Codec.encodeChecked_eq_ok o b

/-- With core framing, checked bytes encode the projection, and the certified decoder
reads exactly that module back. -/
theorem encodeChecked_core {o : Target.Output} {b : ByteArray} (h : encodeChecked o = .ok b) :
    ∃ m l, toCoreModule o.payload = .ok (m, l) ∧ (framing o.encoding = .core →
      Binary.Core.Encodes b.data.toList m ∧ Binary.Core.decode? b = some m) := by
  obtain ⟨m, l, hp, -, hc⟩ := (encodeChecked_eq_ok o b).mp h
  refine ⟨m, l, hp, fun hf => ?_⟩
  rw [hf] at hc
  exact ⟨hc.1, Binary.Core.decode?_eq_some_iff'.mpr hc⟩

/-- With compact-import framing, checked bytes encode the projection in the
compact-import extension grammar. -/
theorem encodeChecked_compact {o : Target.Output} {b : ByteArray}
    (h : encodeChecked o = .ok b) : ∃ m l, toCoreModule o.payload = .ok (m, l) ∧
      (framing o.encoding = .compactImports → Binary.Core.CompactImports.Encodes b.data.toList m) := by
  obtain ⟨m, l, hp, -, hc⟩ := (encodeChecked_eq_ok o b).mp h
  refine ⟨m, l, hp, fun hf => ?_⟩
  rw [hf] at hc
  exact Binary.Core.CompactImports.Decode.decodeModule_sound hc

/-- **The decompiler entry, characterized.** -/
theorem decodeTarget_eq_ok (b : ByteArray) (t : Target.Module) :
    decodeTarget b = .ok t ↔ ∃ m, Binary.Core.Encodes b.data.toList m ∧
      Binary.Core.WithinLocalsLimit m ∧ toTarget m = .ok t :=
  Proofs.Wasm.Wax.Full.Compile.Bridge.Codec.decodeTarget_eq_ok b t

/-- For a consumer that already holds `Encodes b m` (for instance the decompiler's
certified input stage), the bytes' target module is `toTarget m`. -/
theorem decodeTarget_of_encodes {b : ByteArray} {m : Wasm.Module} {t : Target.Module}
    (he : Binary.Core.Encodes b.data.toList m) (hw : Binary.Core.WithinLocalsLimit m)
    (ht : toTarget m = .ok t) : decodeTarget b = .ok t :=
  (decodeTarget_eq_ok b t).mpr ⟨m, he, hw, ht⟩

/-- The decoded target module projects back to the encoded module, with the plain layout. -/
theorem decodeTarget_toCoreModule {b : ByteArray} {t : Target.Module}
    (h : decodeTarget b = .ok t) : ∃ m, Binary.Core.Encodes b.data.toList m ∧
      toCoreModule t = .ok (m, Layout.plain m) := by
  obtain ⟨m, he, -, ht⟩ := (decodeTarget_eq_ok b t).mp h
  exact ⟨m, he, toCoreModule_toTarget ht⟩

/-- **Byte round trip, up to layout.** Bytes checked with core framing decode to the
target module of the same Core module with the plain layout. Only the layout (names,
priorities, features, initializer form) can differ, and `Encodes` erases it. -/
theorem decodeTarget_encodeChecked {o : Target.Output} {b : ByteArray}
    (h : encodeChecked o = .ok b) {m : Wasm.Module} {l : Layout}
    (hp : toCoreModule o.payload = .ok (m, l)) (hf : framing o.encoding = .core)
    (t' : Target.Module) :
    decodeTarget b = .ok t' ↔ toTarget m = .ok t' := by
  obtain ⟨m', l', hp', -, hc⟩ := (encodeChecked_eq_ok o b).mp h
  rw [hp] at hp'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hp').symm
  rw [hf] at hc
  rw [decodeTarget_eq_ok]
  constructor
  · rintro ⟨m'', he, hw, ht⟩
    have : m'' = m' := Option.some.inj
      ((Binary.Core.decode?_complete he hw).symm.trans (Binary.Core.decode?_complete hc.1 hc.2))
    exact this ▸ ht
  · intro ht; exact ⟨m', hc.1, hc.2, ht⟩

end Silmaril.Wasm.Wax.Full.Bridge
