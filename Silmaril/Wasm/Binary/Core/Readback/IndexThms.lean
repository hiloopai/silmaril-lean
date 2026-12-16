module

public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Binary.Core.Readback.Index

public section

namespace Silmaril.Wasm.Binary

/-- Every nonnegative s33 encoding is a u32 encoding of the same index,
including non-minimal encodings. The converse fails for the single byte 0x40. -/
theorem S33.u32 {bs : Bytes} {n : Nat} (h : S33 bs (n : Int)) : U32 bs n :=
  Proofs.Wasm.Binary.Core.Readback.s33_u32 h

/-- Compose entry encodings in order, with any legal u32 count prefix.
The count must fit even if all the individual indices already fit. -/
theorem Vec.of_forall₂ {α β : Type} {G : Bytes → β → Prop} {R : α → β → Prop} {emit : α → Bytes}
    {xs : List α} {ys : List β} {nb : Bytes} (hn : U32 nb xs.length)
    (he : ∀ x y, R x y → G (emit x) y) (h : List.Forall₂ R xs ys) :
    Vec G (nb ++ xs.flatMap emit) ys :=
  Proofs.Wasm.Binary.Core.Readback.vec_of_forall₂ hn he h

namespace Core.Decode

/-- The grammar describes exactly the bytes consumed, even at a nonzero
cursor position. Set `rest = []` for complete consumption of the remaining
input. For indices use `readIdx_sound` and `readIdx_complete`. -/
theorem run_prefix_iff {α : Type} {G : Bytes → α → Prop} {p : DecodeM α}
    (hs : Sound G p) (hc : Complete G p) {c : Cursor} {bs rest : Bytes} {a : α}
    (hp : c.pos ≤ c.bytes.size) (hr : c.rest = bs ++ rest) :
    p.run c = .ok (a, { c with pos := c.pos + bs.length }) ↔ G bs a :=
  Proofs.Wasm.Binary.Core.Readback.run_prefix_iff hs hc hp hr

end Core.Decode
end Silmaril.Wasm.Binary
