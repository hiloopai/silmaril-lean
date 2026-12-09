module

public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.LongestPrefix.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.Thms
import Silmaril.Formats.Tokenization.Literal.Scanner.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization.Vocabulary.Restriction

open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.Tokenization.Literal.Scanner
open Silmaril.Formats.Tokenization.Vocabulary
open Silmaril.Formats.Tokenization.Vocabulary.Restriction

theorem longestPrefixQueries_agree_of_retained {ambient : Catalog} (r : Restriction ambient)
    [DecidablePred (· ∈ r)] (input : Bytes)
    (keep : ∀ key id, ⟨key, .matched id⟩ ∈ (Compiled.compile ambient).scanLongestPrefix input →
      ∃ typedId, ambient.create? id = some typedId ∧ typedId ∈ r) :
    ∀ key ∈ (Compiled.compile ambient).longestPrefixQueries input,
      (Compiled.compile ambient).lookupNat? .ordinary key = r.compile.lookupNat? .ordinary key := by
  intro key queried
  let lookup := (Compiled.compile ambient).lookupNat? .ordinary
  change lookup key = _
  apply Option.ext
  intro id
  rw [Compiled.lookupNat?_eq_some_iff (v := r.compile), row?_compile_iff (r := r)]
  constructor
  · intro found
    have matched := queried_hit_is_matched (fun _ => .punctuation) lookup input queried found
    rw [matchedKeys, List.mem_filterMap] at matched
    obtain ⟨⟨bytes, kind⟩, member, output⟩ := matched
    cases kind with
    | unknown | whitespace => cases output
    | matched value =>
      have spelling : bytes = key := Option.some.inj output
      subst bytes
      have lookupValue := matched_lookup (fun _ => .punctuation) lookup input member
      have sameId : id = value := Option.some.inj (found.symm.trans lookupValue)
      subst value
      exact ⟨Compiled.lookupNat?_eq_some_iff.mp found, keep key id member⟩
  · exact fun ⟨row, _⟩ => Compiled.lookupNat?_eq_some_iff.mpr row

end Silmaril.Proofs.Formats.Tokenization.Vocabulary.Restriction
