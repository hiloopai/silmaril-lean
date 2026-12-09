module

public import Silmaril.Formats.Tokenization.Vocabulary.Defs
public import Silmaril.Formats.Tokenization.Literal.Scanner.Defs

/-! # Longest-prefix decisions on ordinary byte spellings

Use the Literal scanner's longest-first branch at every byte position it
visits. All bytes share one class, so the candidate lengths range from the
remaining input length down to one. The first hit consumes its spelling.
If every probe misses, consume one byte as unknown and continue. At EOF the
scan stops without a probe. Empty spellings and special IDs are outside the
candidate set. The reference scan performs a fresh exact lookup per probe.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Vocabulary.Compiled

open Silmaril.Formats.Tokenization.Literal

/-- Scan raw bytes, recording the original spelling and natural ID of each hit. -/
def scanLongestPrefix (v : Compiled) (input : Bytes) : List (Scanner.Token UInt8 Nat) :=
  Scanner.scanBy (fun _ => .punctuation) (v.lookupNat? .ordinary) input

/-- The exact keys probed, in order, including misses and winning keys. -/
def longestPrefixQueries (v : Compiled) (input : Bytes) : List Bytes :=
  Scanner.queriesBy (fun _ => .punctuation) (v.lookupNat? .ordinary) input

end Silmaril.Formats.Tokenization.Vocabulary.Compiled

end
