module

public import Lean.Data.Name

/-! The import index for the audited seven-row `cl100k_base` fixture. The
digest identifies the upstream ordinary artifact. The special IDs come from
the pinned encoding constructor. -/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k

structure ShardRef where
  moduleName : Lean.Name
  ids : List Nat

/-- The selected original IDs, with uniqueness across both namespaces. -/
structure Manifest where
  releaseCommit : String
  ordinaryArtifact : String
  ordinarySha256 : String
  specialSource : String
  ordinary : ShardRef
  special : ShardRef
  uniqueIds : (ordinary.ids ++ special.ids).Nodup

def manifest : Manifest where
  releaseCommit := "97e49cbadd500b5cc9dbb51a486f0b42e6701bee"
  ordinaryArtifact := "https://openaipublic.blob.core.windows.net/encodings/cl100k_base.tiktoken"
  ordinarySha256 := "223921b76ee99bde995b7ff738513eef100fb51d18c93597a113bcffe865b2a7"
  specialSource := "tiktoken_ext/openai_public.py"
  ordinary := ⟨`Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Ordinary.Defs,
    [71, 383, 16275, 105, 15406]⟩
  special := ⟨`Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k.Special.Defs,
    [100257, 100276]⟩
  uniqueIds := by decide

end Silmaril.Formats.Tokenization.Vocabulary.Tiktoken.Cl100k
