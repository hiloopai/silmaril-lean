module

public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Thms

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary.Tiktoken

open Silmaril.Formats.Tokenization.Vocabulary
open Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

private theorem included_of_filter {small parent : Compiled} (ids : List Nat)
    (rows : small.catalog.rows = parent.catalog.rows.filter (fun row => ids.contains row.1)) :
    small.Included parent := by
  intro id row found
  have mem := Catalog.row?_eq_some_iff.mp found
  rw [rows] at mem
  exact Catalog.row?_eq_some_iff.mpr (List.mem_filter.mp mem).1

public theorem cl100kRestriction_included : cl100kRestriction.Included cl100kParent :=
  included_of_filter [16275, 105, 100257] rfl

public theorem o200kRestriction_included : o200kRestriction.Included o200kParent :=
  included_of_filter [38207, 105, 199999] rfl

end Silmaril.Proofs.Formats.Tokenization.Vocabulary.Tiktoken
