module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Index

namespace Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

open Literal (utf8)

@[expose] public section

structure NamedSpecial where
  marker : String
  id : Nat

def NamedSpecial.toRow (entry : NamedSpecial) : Nat × Row :=
  (entry.id, .spelled .special (utf8 entry.marker))

def cl100kSpecials : List NamedSpecial :=
  [⟨"<|endoftext|>", 100257⟩, ⟨"<|endofprompt|>", 100276⟩]

end

namespace Cl100k.Special

/-- Checked named special rows for this fixture. -/
public def vocab : Compiled :=
  (Compiled.ofRows? (cl100kSpecials.map NamedSpecial.toRow)).get (by decide)

public theorem rows_eq : vocab.catalog.rows = cl100kSpecials.map NamedSpecial.toRow := by rfl

public theorem ids_eq : vocab.catalog.rows.map Prod.fst = manifest.special.ids := by rfl

public theorem lookup_endoftext :
    vocab.lookupNat? .special (utf8 "<|endoftext|>") = some 100257 := by decide

end Cl100k.Special

end Silmaril.Formats.Tokenization.Vocabulary.Tiktoken
