module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Executable regression tests: KTree bytes → Wax → `.plain` WAT → Core → bytes

These `#guard`s run in the interpreter. They are executable evidence on the sample, not proofs;
the general statements are in `KTreesBytesWat.Thms`. Each runs `decompileBytes`, `render`,
production `compileWat`, `CoreWat.textCore` and the encoder:
* The encoder's bytes `ktreesSampleBytes` come back exactly (raw equality).
* The padded, non-canonical encoding comes back as `ktreesSampleBytes`, its canonical form,
  which differs from the input.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBytesWatTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

def throughWat (bytes : List UInt8) : Option (List UInt8) :=
  (Convert.decompileBytes ⟨bytes.toArray⟩).toOption.bind fun a =>
    (Render.render a).toOption.bind fun s =>
      (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind fun w =>
        (CoreWat.textCore w).bind fun m => (Binaryen.Exe.encodeModule? m).toOption

-- Encoder bytes: raw equality.
#guard throughWat ktreesSampleBytes == some ktreesSampleBytes

-- Padded bytes: the canonical form, not the input.
#guard throughWat ktreesSamplePaddedBytes == some ktreesSampleBytes
#guard throughWat ktreesSamplePaddedBytes != some ktreesSamplePaddedBytes

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBytesWatTests
