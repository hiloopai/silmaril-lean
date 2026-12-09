module

public import Silmaril.Prelude.Stream.Defs
public import Init.Data.List.OfFn
public import Init.Data.List.Lemmas

/-! # Finite bit streams

A raw view gives a total bit source and a declared bit length. Its prefix runs from
offset zero up to EOF (the declared length). The source can have arbitrary bits at
and beyond EOF. All other raw representations derive from one bit source.

A valid value has a canonical false tail. The length is part of the value: trailing
false bits before EOF are data, and a single source may satisfy several length bounds.
-/

@[expose] public section

namespace Silmaril.Streams

/-- A coherent source with a declared length in bits. -/
structure FiniteRaw where
  bits : BitStream
  bitLength : Nat

namespace FiniteRaw

/-- Read a bit before EOF. The first bit has offset zero. -/
def get? (s : FiniteRaw) (i : Nat) : Option Bool :=
  if i < s.bitLength then some (s.bits.get i) else none

/-- The observed bits in stream order, including any trailing false bits before EOF. -/
def toList (s : FiniteRaw) : List Bool :=
  List.ofFn (fun i : Fin s.bitLength => s.bits.get i)

end FiniteRaw

/-- All bits at or after the given EOF are false. -/
def HasZeroTail (bits : BitStream) (bitLength : Nat) : Prop :=
  ∀ i, bitLength ≤ i → bits.get i = false

/-- A proof-only assertion that some finite bound exists. -/
def IsFinite (bits : BitStream) : Prop :=
  ∃ bitLength, HasZeroTail bits bitLength

/-- A finite bit stream with a specified length and a canonical false tail. -/
structure FiniteValid extends FiniteRaw where
  zeroTail : HasZeroTail bits bitLength

namespace FiniteValid

/-- The canonical bit stream for a list, with false after the end of the list. -/
def ofList (xs : List Bool) : FiniteValid where
  bits := ⟨fun i => xs.getD i false⟩
  bitLength := xs.length
  zeroTail := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- The observed bits of a valid stream. -/
def toList (s : FiniteValid) : List Bool := s.toFiniteRaw.toList

end FiniteValid

/-- Keep the declared prefix and replace the rest of the source with false. -/
def FiniteRaw.normalize (s : FiniteRaw) : FiniteValid := FiniteValid.ofList s.toList

end Silmaril.Streams
