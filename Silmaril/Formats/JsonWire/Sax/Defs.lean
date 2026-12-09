module

public import Silmaril.Formats.JsonWire.Ast.Defs

/-! Reconstruction from structural JSON events, independent of wire syntax and number profile. -/

@[expose] public section

namespace Silmaril.Formats.JsonWire.Sax

variable {N : Type}

/-- The array and object procedures consume the matching close as well as the contents.
Fuel bounds recursive calls along a path. The public readers supply it automatically. -/
def readAux : Nat → (i : JsonIx) → List (Event N) → Option (Syn N i × List (Event N))
  | 0, _, _ => none
  | _ + 1, .val, .scalar s :: rest => some (.scalar s, rest)
  | f + 1, .val, .startArray :: es => do
      let (xs, rest) ← readAux f .arr es
      return (.list xs, rest)
  | f + 1, .val, .startObject :: es => do
      let (xs, rest) ← readAux f .obj es
      return (.map xs, rest)
  | _ + 1, .arr, .endArray :: rest => some (.nil, rest)
  | f + 1, .arr, es => do
      let (v, tail) ← readAux f .val es
      let (xs, rest) ← readAux f .arr tail
      return (.cons v xs, rest)
  | _ + 1, .obj, .endObject :: rest => some (.objNil, rest)
  | f + 1, .obj, .key k :: es => do
      let (v, tail) ← readAux f .val es
      let (xs, rest) ← readAux f .obj tail
      return (.objCons k v xs, rest)
  | _, _, _ => none

/-- Reconstruct one value and return the untouched suffix, even if it is malformed. -/
def readPrefix? (es : List (Event N)) : Option (Ast N × List (Event N)) :=
  readAux (2 * es.length + 1) .val es

/-- Require one complete value. No events may follow it. -/
def read? (es : List (Event N)) : Option (Ast N) := do
  let (v, rest) ← readPrefix? es
  if rest.isEmpty then some v else none

end Silmaril.Formats.JsonWire.Sax
