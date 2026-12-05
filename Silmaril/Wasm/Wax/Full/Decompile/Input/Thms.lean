module

public import Silmaril.Wasm.Wax.Full.Decompile.Input.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Input

@[expose] public section

/-! # The decompiler's input stage: what is accepted and how rejections are classified

* `ofModule` accepts exactly the valid modules and returns them unchanged.
* `ofBytes` returns the module the bytes encode (the unique one, by functionality of the
  binary grammar), validated. Its two errors are exact: `undecodable d` exactly when the
  decoder fails with `d`, and `invalid` exactly when the decoder succeeds on a module that
  is not valid. A decodable valid module is always accepted.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Input

open Silmaril.Wasm

/-- `ofModule` returns its input. -/
theorem ofModule_ok {m : Module} {v : Valid} (h : ofModule m = .ok v) : v.module = m :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofModule_ok h

/-- `ofModule` fails only with `invalid`, and only on invalid modules. -/
theorem ofModule_error {m : Module} {e : InputError} (h : ofModule m = .error e) :
    e = .invalid ∧ ¬ Validation.ModuleValid m :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofModule_error h

/-- `ofModule` accepts exactly the valid modules. -/
theorem ofModule_ok_iff {m : Module} : (∃ v, ofModule m = .ok v) ↔ Validation.ModuleValid m :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofModule_ok_iff

/-- An accepted input is what the decoder returns. -/
theorem ofBytes_ok {b : ByteArray} {v : ValidBytes b} (h : ofBytes b = .ok v) :
    Binary.Core.Decode.decodeModule b = .ok v.module :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofBytes_ok h

/-- `undecodable` reports exactly the decoder's failures. -/
theorem ofBytes_undecodable_iff {b : ByteArray} {d : String} :
    ofBytes b = .error (.undecodable d) ↔ Binary.Core.Decode.decodeModule b = .error d :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofBytes_undecodable_iff

/-- `invalid` reports exactly the decoded modules that are not valid. -/
theorem ofBytes_invalid_iff {b : ByteArray} :
    ofBytes b = .error .invalid ↔
      ∃ m, Binary.Core.Decode.decodeModule b = .ok m ∧ ¬ Validation.ModuleValid m :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofBytes_invalid_iff

/-- After `invalid`, no module the bytes encode is valid. -/
theorem ofBytes_invalid_encodes {b : ByteArray} (h : ofBytes b = .error .invalid) {m : Module}
    (he : Binary.Core.Encodes b.data.toList m) : ¬ Validation.ModuleValid m :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofBytes_invalid_encodes h he

/-- A decodable valid module is accepted, unchanged. -/
theorem ofBytes_complete {b : ByteArray} {m : Module}
    (hd : Binary.Core.Decode.decodeModule b = .ok m) (hm : Validation.ModuleValid m) :
    ∃ v, ofBytes b = .ok v ∧ v.module = m :=
  Proofs.Wasm.Wax.Full.Decompile.Input.ofBytes_complete hd hm

end Silmaril.Wasm.Wax.Full.Decompile.Input
