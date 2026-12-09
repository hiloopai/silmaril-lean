module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Index

namespace Silmaril.Formats.Tokenization.Vocabulary.Tiktoken

@[expose] public section

/-- The rank in the upstream artifact is also the original ordinary token ID. -/
structure Mergeable where
  bytes : Bytes
  rank : Nat

def Mergeable.toRow (entry : Mergeable) : Nat × Row :=
  (entry.rank, .spelled .ordinary entry.bytes)

def cl100kMergeable : List Mergeable :=
  [⟨[0x68], 71⟩, ⟨[0x68, 0x65], 383⟩,
   ⟨[0xe2, 0x82], 16275⟩, ⟨[0xac], 105⟩, ⟨[0xe2, 0x82, 0xac], 15406⟩]

end

namespace Cl100k.Ordinary

/-- Checked ordinary rows for this fixture. -/
public def vocab : Compiled :=
  (Compiled.ofRows? (cl100kMergeable.map Mergeable.toRow)).get (by decide)

public theorem rows_eq : vocab.catalog.rows = cl100kMergeable.map Mergeable.toRow := by rfl

public theorem ids_eq : vocab.catalog.rows.map Prod.fst = manifest.ordinary.ids := by rfl

public theorem lookup_he : vocab.lookupNat? .ordinary [0x68, 0x65] = some 383 := by decide

end Cl100k.Ordinary

end Silmaril.Formats.Tokenization.Vocabulary.Tiktoken
