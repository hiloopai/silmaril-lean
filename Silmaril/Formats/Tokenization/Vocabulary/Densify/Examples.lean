module

public import Silmaril.Formats.Tokenization.Vocabulary.Densify.Thms

/-! # Stable densification of sparse IDs

The rows appear in unsorted order with unequal gaps. The two ordinary
nonempty spellings split the UTF-8 bytes of `é`. The catalog also contains
an unspelled ID and an empty spelling in each namespace.
-/

namespace Silmaril.Formats.Tokenization.Vocabulary.Densify.Examples

private def rows : List (Nat × Row) :=
  [(400, .spelled .ordinary [0xc3]), (9, .unspelled), (1003, .spelled .special []),
   (72, .spelled .ordinary []), (28, .spelled .ordinary [0xa9])]

private def sparse : Compiled := (Compiled.ofRows? rows).get (by decide)
private def dense : Compiled := sparse.densify

example : [400, 9, 1003, 72, 28, 0].map sparse.toDenseNat? =
    [some 0, some 1, some 2, some 3, some 4, none] := by decide

example : (List.range 6).map sparse.fromDenseNat? =
    [some 400, some 9, some 1003, some 72, some 28, none] := by decide

-- Even with a common denominator, an affine function cannot realize this map.
example : ¬ ∃ a b scale : Int, scale ≠ 0 ∧ ∀ id n : Nat, sparse.toDenseNat? id = some n →
    a * (id : Int) + b = scale * (n : Int) := by
  rintro ⟨a, b, scale, nonzero, affine⟩
  have first := affine 400 0 (by decide)
  have second := affine 9 1 (by decide)
  have third := affine 1003 2 (by decide)
  omega

example : ¬ sparse.Included dense := by
  intro inclusion
  have h := inclusion (id := 400) (row := .spelled .ordinary [0xc3]) (by decide)
  exact (by decide : dense.row? 400 ≠ some (.spelled .ordinary [0xc3])) h

example : dense.row? 1 = some .unspelled ∧ dense.row? 5 = none := by decide
example : dense.decodeNat? .ordinary 1 = none ∧ dense.decodeNat? .special 1 = none := by decide
example : dense.lookupNat? .ordinary [] = some 3 ∧ dense.lookupNat? .special [] = some 2 := by decide
example : dense.decodeNat? .ordinary 3 = some [] ∧ dense.decodeNat? .special 2 = some [] := by decide
example : dense.lookupNat? .ordinary [0xc3] = some 0 := by decide

private def lead : sparse.Id := (sparse.create? 400).get (by decide)
private def trail : sparse.Id := (sparse.create? 28).get (by decide)
private def pieces : List (Piece sparse.Id) := [⟨lead, [0xc3]⟩, ⟨trail, [0xa9]⟩]

example : sparse.densify.lookup? .ordinary [0xc3] = some (sparse.toDense lead) := by decide
example : (sparse.toDense lead).erase = 0 ∧ sparse.fromDense (sparse.toDense lead) = lead := by decide

example : dense.Parse (pieces.map (Piece.map sparse.toDense)) [0xc3, 0xa9] := by
  apply (sparse.parse_toDense_iff pieces _).mpr
  rw [Compiled.parse_iff]
  constructor
  · simp [pieces, Compiled.family, Compiled.decode?]
    decide
  · rfl

example : (locate 9 (pieces.map (Piece.map sparse.toDense))).map
    (fun item => (item.start, item.stop, item.token.lexeme)) =
    [(9, 10, [0xc3]), (10, 11, [0xa9])] := by decide

end Silmaril.Formats.Tokenization.Vocabulary.Densify.Examples
