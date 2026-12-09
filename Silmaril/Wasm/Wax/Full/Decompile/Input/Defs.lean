module

public import Silmaril.Wasm.Binary.Core.DecodeSound
public import Silmaril.Wasm.Validation.Check.ValidateFinal

@[expose] public section

/-! # Wax decompiler input: certified decoding and validation

The Wasm → Wax decompiler starts from a WebAssembly module, given either as the
repository's abstract syntax (`Silmaril.Wasm.Module`) or as bytes. This header fixes
what the decompiler accepts and how it reports what it rejects, before any conversion:

* `ofModule m` succeeds exactly when `m` is valid (`Validation.ModuleValid`), and then
  returns `m` with its module type and the typing derivation;
* `ofBytes b` first runs the repository's Core 3.0 decoder `Binary.Core.Decode.decodeModule`.
  A result `m` is the module `b` encodes (`decodeModule_sound`; by `Binary.Core.functional`
  it is the only one). It then validates `m` as `ofModule` does.

The two rejections are reported separately (`InputError`):

* `undecodable d`: the decoder rejected the bytes with diagnostic `d`. The decoder is sound
  and complete for the Core 3.0 binary grammar up to its locals limit
  (`Binary.Core.decode?_eq_none_iff`), so the bytes encode no module with at most
  `Decode.maxLocals` locals per function: they are malformed, use something outside Core 3.0
  (for example threads or stack switching), or exceed the locals limit
  (`ofBytes_undecodable_malformed`).
* `invalid`: the bytes encode a module, and that module is not valid. This is exact:
  `validate?` is sound and complete (`Validation.validate?_isSome_iff`).

Upstream Wax (`v0.3.0`, `src/bin/main.ml`) validates text input but treats binary input as
trusted unless `--validate` is given, and leaves most invalid modules to its Wax type
checker. Here validation is a precondition for both input forms, and later stages use the
typing derivation it returns to recover expressions from stack code
(`docs/projects/wasm-wax-decompile.md`).

Custom sections, including the `name` section, are not part of `Wasm.Module`: the decoder
checks their framing and discards them. Names and other custom content are therefore not
available through this interface.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Input

open Silmaril.Wasm

/-- Why the decompiler's input was rejected before conversion. -/
inductive InputError where
  /-- The repository decoder rejected the bytes (malformed, or outside its coverage). -/
  | undecodable (detail : String)
  /-- The input is (or the bytes encode) a module that is not valid. -/
  | invalid
  deriving DecidableEq, Repr

/-- A valid module with its module type and typing derivation. -/
structure Valid where
  module : Module
  type : Validation.CModuleType
  ok : Validation.ModuleOk module type

/-- A valid module that the bytes `b` encode. -/
structure ValidBytes (b : ByteArray) extends Valid where
  encodes : Binary.Core.Encodes b.data.toList module

/-- Accept exactly the valid modules. -/
def ofModule (m : Module) : Except InputError Valid :=
  match h : Validation.validate? m with
  | some mt => .ok ⟨m, mt, Validation.validate?_sound h⟩
  | none => .error .invalid

/-- Decode with the certified decoder, then validate. -/
def ofBytes (b : ByteArray) : Except InputError (ValidBytes b) :=
  match hd : Binary.Core.Decode.decodeModule b with
  | .error d => .error (.undecodable d)
  | .ok m =>
    match hv : Validation.validate? m with
    | some mt => .ok ⟨⟨m, mt, Validation.validate?_sound hv⟩, Binary.Core.Decode.decodeModule_sound hd⟩
    | none => .error .invalid

end Silmaril.Wasm.Wax.Full.Decompile.Input
