module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.BytesGrammar

@[expose] public section

/-! # `decompileBytes` on any bytes in the binary grammar

This generalizes the encoder-only bridge (`decompileBytes_of_encoded_decompile`, #8878) to every
input. Take a module `m` that production `decompile` accepts with AST `d`. Then production
`decompileBytes b = .ok d` holds:
* for any bytes `b` that the certified decoder reads to `m` (`decompileBytes_of_decode_decompile`);
* for any bytes `b` that the binary grammar relates to `m` (`Binary.Core.Encodes`), with `m`
  within the decoder's locals limit (`decompileBytes_of_encodes_decompile`).

The grammar allows any encoding of `m`: padded LEB128s, custom sections anywhere it permits
them, and so on. It is not restricted to the encoder's canonical output.

The proof uses the decoder's completeness (`decode?_complete`), the input stage
(`Input.ofBytes_complete`), and validity from decompile success (`valid_of_decompile`). The
decompilability hypothesis and `Encodes`/`WithinLocalsLimit` are preserved as stated. Nothing
here is about Wasm semantics or recompilation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile

/-- **Decode premise.** Bytes the decoder reads to a decompilable module decompile to its AST. -/
theorem decompileBytes_of_decode_decompile {m : Silmaril.Wasm.Module} {d : Module Loc}
    {b : ByteArray} (hd : Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok m)
    (hdec : Convert.decompile m = .ok d) : Convert.decompileBytes b = .ok d :=
  Proofs.Wasm.Wax.Full.Decompile.BytesGrammar.of_decode hd hdec

/-- **Grammar premise.** Any bytes in the binary grammar of a decompilable module, within the
decoder's locals limit, decompile to its AST. -/
theorem decompileBytes_of_encodes_decompile {m : Silmaril.Wasm.Module} {d : Module Loc}
    {b : ByteArray} (hdec : Convert.decompile m = .ok d)
    (hmax : Silmaril.Wasm.Binary.Core.WithinLocalsLimit m)
    (he : Silmaril.Wasm.Binary.Core.Encodes b.data.toList m) : Convert.decompileBytes b = .ok d :=
  Proofs.Wasm.Wax.Full.Decompile.BytesGrammar.of_encodes hdec hmax he

end Silmaril.Wasm.Wax.Full.Decompile
