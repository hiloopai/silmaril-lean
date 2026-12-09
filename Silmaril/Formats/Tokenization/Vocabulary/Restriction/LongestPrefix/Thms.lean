module

public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.LongestPrefix.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.Thms
import Silmaril.Formats.Tokenization.Literal.Scanner.Thms
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Restriction.LongestPrefix

public section

namespace Silmaril.Formats.Tokenization.Vocabulary.Restriction

open Silmaril.Formats.Tokenization.Literal

variable {ambient : Catalog} (r : Restriction ambient) [DecidablePred (· ∈ r)]

/-- Agreement on the ambient scan's actual queries preserves the full token
stream, including the original slices, IDs and unknown bytes. -/
theorem scanLongestPrefix_eq_of_agree (input : Bytes)
    (agree : ∀ key ∈ (Compiled.compile ambient).longestPrefixQueries input,
      (Compiled.compile ambient).lookupNat? .ordinary key = r.compile.lookupNat? .ordinary key) :
    (Compiled.compile ambient).scanLongestPrefix input = r.compile.scanLongestPrefix input :=
  Scanner.scanBy_agree (fun _ => .punctuation) input agree

/-- Retaining the ambient winners preserves all its visited lookup results.
Any ambient miss remains a miss because compilation only removes rows. -/
theorem longestPrefixQueries_agree_of_retained (input : Bytes)
    (keep : ∀ key id, ⟨key, .matched id⟩ ∈ (Compiled.compile ambient).scanLongestPrefix input →
      ∃ typedId, ambient.create? id = some typedId ∧ typedId ∈ r) :
    ∀ key ∈ (Compiled.compile ambient).longestPrefixQueries input,
      (Compiled.compile ambient).lookupNat? .ordinary key = r.compile.lookupNat? .ordinary key :=
  Proofs.Formats.Tokenization.Vocabulary.Restriction.longestPrefixQueries_agree_of_retained
    r input keep

/-- A restriction preserving the matched IDs of the ambient scan preserves
its deterministic longest-prefix decisions on this input. -/
theorem scanLongestPrefix_eq_of_retained (input : Bytes)
    (keep : ∀ key id, ⟨key, .matched id⟩ ∈ (Compiled.compile ambient).scanLongestPrefix input →
      ∃ typedId, ambient.create? id = some typedId ∧ typedId ∈ r) :
    (Compiled.compile ambient).scanLongestPrefix input = r.compile.scanLongestPrefix input :=
  r.scanLongestPrefix_eq_of_agree input (r.longestPrefixQueries_agree_of_retained input keep)

end Silmaril.Formats.Tokenization.Vocabulary.Restriction

end
