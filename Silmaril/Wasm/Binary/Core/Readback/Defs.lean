module

public import Silmaril.Wasm.Binary.Core.Decode

@[expose] public section

/-! # Read-back: completeness of the executable decoder

`DecodeSound.lean` proves the decoder `Binary.Core.decode?` **sound**: whatever it returns
is encoded by its input in the specification's grammar. This topic proves the converse
direction, production by production: the decoder's readers **read back** every encoding the
grammar admits.

`ReadsBack p bs a` says that the reader `p`, started on any input whose remaining bytes begin
with `bs` (at a position inside the input, the invariant every reader keeps), succeeds with the
value `a` and stops exactly after `bs`, whatever follows.
`Complete G p` says that `p` reads back every pair that the production `G` relates.

The two directions are stated independently. Soundness is a law for the *admitted outputs* of
the decoder; completeness says which *inputs* are admitted. Neither is derived from the other,
and neither is phrased through a comparison of outputs.
-/

namespace Silmaril.Wasm.Binary.Core.Decode

open Silmaril.Wasm

/-- The reader `p` reads the bytes `bs` back as `a`: from every cursor whose remaining input
begins with `bs`, it succeeds with `a` and advances by exactly `bs.length`. -/
def ReadsBack {α : Type} (p : DecodeM α) (bs : Bytes) (a : α) : Prop :=
  ∀ ⦃c : Cursor⦄ ⦃rest : Bytes⦄, c.pos ≤ c.bytes.size → c.rest = bs ++ rest →
    p.run c = .ok (a, { c with pos := c.pos + bs.length })

/-- The reader `p` is complete for the production `G`: it reads back every encoding `G`
admits. -/
def Complete {α : Type} (G : Bytes → α → Prop) (p : DecodeM α) : Prop :=
  ∀ ⦃bs : Bytes⦄ ⦃a : α⦄, G bs a → ReadsBack p bs a

end Silmaril.Wasm.Binary.Core.Decode
