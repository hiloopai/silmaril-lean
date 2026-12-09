module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Sections.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.Decode.Sections

public section

/-! # Section framing: readback laws

The section layer of the module decoder reads back what the module writer frames.

* `uleb?_uleb`: the bounded LEB128 reader inverts the writer's `uleb` on any
  continuation.
* `splitSections_frames`: a concatenation of frames splits back into exactly its ids
  and payloads.
* `sect_ok`: a successful `sect id c` appends the frame of `c`'s bytes.
* `splitModule_write`: a module written as the header followed by `sect`s, as
  `Binary.output` writes every section, splits back into the ids and contents that the
  sections were written with. This holds whatever the contents are, including custom
  sections. So the payload decoders of `Decode.Module` receive exactly the bytes the
  writer's section encoders produced.
-/

namespace Silmaril.Wasm.Wax.Full.Binary.Decode

open Silmaril.Wasm.Wax.Full.Binary

theorem uleb?_uleb (k n : Nat) (r : List UInt8) (h : (uleb n).length ≤ k) :
    uleb? k (uleb n ++ r) = some (n, r) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.uleb?_uleb k n r h

theorem uleb_length_le (k n : Nat) (hk : 0 < k) (h : n < 2 ^ (7 * k)) :
    (uleb n).length ≤ k :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.uleb_length_le k n hk h

theorem splitSections_frames (ss : List (Nat × List UInt8))
    (h : ∀ s ∈ ss, s.1 < 256 ∧ s.2.length < 2 ^ 32) (fuel off : Nat) (hf : ss.length ≤ fuel) :
    (splitSections fuel off (ss.flatMap frame)).map (·.map fun r => (r.id, r.payload)) =
      .ok ss :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.splitSections_frames ss h fuel off hf

theorem sect_ok {id : Nat} {c : Enc Unit} {s s' : Out} (h : (sect id c).run s = .ok ((), s')) :
    ∃ o : Out, Binary.run c = .ok o ∧ o.bytes.size < 2 ^ 32 ∧
      s'.bytes.toList = s.bytes.toList ++ frame (id, o.bytes.toList) :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.sect_ok h

theorem splitModule_write (l : List (Nat × Enc Unit)) (hl : ∀ p ∈ l, p.1 < 256) {o : Out}
    (h : (do bytes header; l.forM fun p => sect p.1 p.2 : Enc Unit).run {} = .ok ((), o)) :
    ∃ qs : List (Nat × List UInt8),
      l.mapM (fun p => (Binary.run p.2).map fun o => (p.1, o.bytes.toList)) = .ok qs ∧
      (splitModule o.bytes.toList).map (·.map fun r => (r.id, r.payload)) = .ok qs :=
  Proofs.Wasm.Wax.Full.Compile.Binary.Decode.splitModule_write l hl h

end Silmaril.Wasm.Wax.Full.Binary.Decode
