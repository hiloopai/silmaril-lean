module

public import Silmaril.Prelude.ByteStruct.Defs
public import Silmaril.Prelude.ByteStruct.Reflection.Values
public import Silmaril.Prelude.CName.Defs
public import Silmaril.Prelude.LayoutTree.Named.Defs
public import Silmaril.Prelude.LayoutTree.Normal.Evidence
public import Silmaril.Prelude.StructLayout.Thms

/-! Decode a generated getter using the field's own byte codec. -/

@[expose] public section

namespace Silmaril.ByteStruct

open StructLayout
universe u
variable {P : Type u} (profile : P) {S : Type} {m : Mode} {L : Schema S m}

-- The selected schema fixes the alignment when a wrapper is nested.
instance : Alignment profile (Canonical L) := ⟨L.alignment, L.alignment_pos⟩
instance : Alignment profile (Full L) := ⟨L.alignment, L.alignment_pos⟩

/-- Check the field alignments without reducing the complete placement plan. -/
theorem padding_of_all_one (l : Static S)
    (h : l.fields.all (fun f => f.align == 1) = true) : l.plan.padding l.tailPad = [] :=
  l.padding_of_one () fun f hf => eq_of_beq ((List.all_eq_true.mp h) f hf)

end Silmaril.ByteStruct

namespace Silmaril.StructLayout.Getter

variable {S T : Type} {m : Mode} {L : Schema S m} {get : S → T}
  [Blob.Image T] [Representative T] [Blob.Bytes T] [Blob.Decoder (ByteStruct.codec T)]
  (g : Getter L get)

/-- Pass `()` for a static layout or the shape-determining state for a dynamic one. -/
def read? (x : m.Input S) (b : ByteArray) : Option T :=
  g.decode? x (ByteStruct.codec T) b

/-- Unspecified bytes outside the selected field cannot affect the result. -/
theorem read_valid {s : S} {b : ByteArray} (h : L.Valid s (Blob.ofBytes b)) :
    g.read? (m.input s) b = some (get s) :=
  g.decode_valid (ByteStruct.codec T) rfl h

theorem read_encode (s : S) : g.read? (m.input s) (L.encode s) = some (get s) :=
  g.read_valid (L.encode_valid s)

end Silmaril.StructLayout.Getter
