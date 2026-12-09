module

import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Ordinary.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Thms
meta import Lean.Elab.Command

namespace Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Ordinary

open Lean Elab Command in
run_cmd do
  let fixture := `Silmaril.Formats.Tokenization.Vocabulary.Tiktoken
  let expected := #[fixture ++ `Cl100k.Index, fixture ++ `Cl100k.Ordinary.Defs]
  let loaded := (← getEnv).allImportedModuleNames.filter (fixture.isPrefixOf ·)
  unless loaded.size == expected.size && expected.all loaded.contains do
    throwError "Unexpected fixture imports: {loaded.toList}"

example : (383, Row.spelled .ordinary [0x68, 0x65]) ∈ vocab.catalog.rows :=
  Compiled.lookupNat?_rows_iff.mp lookup_he

example : 383 ∈ manifest.ordinary.ids := by
  rw [← ids_eq]
  exact List.mem_map_of_mem (f := Prod.fst) (Compiled.lookupNat?_rows_iff.mp lookup_he)

end Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Ordinary
