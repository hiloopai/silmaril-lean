module

public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Thms

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary.Tiktoken

open Silmaril.Formats.Tokenization.Vocabulary
open Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

private theorem cl100kParent_row_of_mem {id : Nat} {row : Row}
    (mem : (id, row) ∈ cl100kMergeable.map Mergeable.toRow ++
      cl100kSpecials.map NamedSpecial.toRow) : cl100kParent.row? id = some row :=
  Catalog.row?_eq_some_iff.mpr mem

public theorem cl100kOrdinary_included : Cl100k.Ordinary.vocab.Included cl100kParent := by
  intro id row found
  have mem := Catalog.row?_eq_some_iff.mp found
  rw [Cl100k.Ordinary.rows_eq] at mem
  exact cl100kParent_row_of_mem (List.mem_append_left _ mem)

public theorem cl100kSpecial_included : Cl100k.Special.vocab.Included cl100kParent := by
  intro id row found
  have mem := Catalog.row?_eq_some_iff.mp found
  rw [Cl100k.Special.rows_eq] at mem
  exact cl100kParent_row_of_mem (List.mem_append_right _ mem)

end Silmaril.Proofs.Formats.Tokenization.Vocabulary.Tiktoken
