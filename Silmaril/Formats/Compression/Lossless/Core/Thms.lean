module

public import Silmaril.Formats.Compression.Lossless.Core.Defs

/-! Laws of the minimal core: uniqueness of the denoted plaintext, and the
relational implementation laws. A sound encoder and a sound decoder for a
lawful code recover the plaintext. A sound and complete decoder succeeds
exactly on the relation. Function adapters are deterministic and always
produce an outcome. Mathlib-free. -/

public section

namespace Silmaril.Formats.Compression.Lossless

universe u v w

variable {ε : Type u} {α : Type v} {I : Type v} {O : Type w}

/-- A stored form denotes at most one plaintext. -/
theorem eq_of_rel (L : Lossless α) {x y : α} {stored : Bytes} (hx : L.rel stored x)
    (hy : L.rel stored y) : x = y :=
  L.lawful hx hy

/-- A sound encoder and a sound decoder for a lawful relation are lossless. -/
theorem lossless {encode : Run ε α Bytes} {decode : Run ε Bytes α} {R : Rel α} (lawful : R.Lawful)
    (encodeSound : encode.EncodeSound R) (decodeSound : decode.DecodeSound R)
    {x y : α} {stored : Bytes} (encoded : encode x (.ok stored))
    (decoded : decode stored (.ok y)) : y = x :=
  lawful (decodeSound stored y decoded) (encodeSound x stored encoded)

/-- A sound and complete decoder succeeds exactly on the relation. -/
theorem sound_complete_iff {decode : Run ε Bytes α} {R : Rel α} (sound : decode.DecodeSound R)
    (complete : decode.DecodeComplete R) (stored : Bytes) (x : α) :
    decode stored (.ok x) ↔ R stored x :=
  ⟨sound stored x, complete stored x⟩

/-- Function adapters are deterministic. -/
theorem ofFunction_deterministic (f : I → Except ε O) : (Run.ofFunction f).Deterministic :=
  fun _ _ _ h h' => h.symm.trans h'

/-- Function adapters always produce an outcome. -/
theorem ofFunction_progress (f : I → Except ε O) : (Run.ofFunction f).Progress :=
  fun input => ⟨f input, rfl⟩

end Silmaril.Formats.Compression.Lossless
