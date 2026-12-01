module

import Silmaril.Formats.Tokenization.Institution.Thms

/-!
# Tokenizer institution — smoke examples

A concrete, checked worked example for `Silmaril.Formats.Tokenization.Inst`.

## Setup

We use `Bool` as the token type: `false` represents the "lo" token and `true` the "hi" token.
Each token has a fixed two-byte spelling:

| token   | bytes (hex)       | ASCII  |
|---------|-------------------|--------|
| `false` | `[0x6C, 0x6F]`    | `"lo"` |
| `true`  | `[0x68, 0x69]`    | `"hi"` |

A sentence `⟨tokens, bs⟩` is satisfied by this model iff `bs` is exactly the concatenation of
the tokens' spellings in order.  We check one satisfied sentence and confirm that a sentence
with the wrong byte order is not satisfied.
-/

namespace Silmaril.Formats.Tokenization.Inst.Examples

open CategoryTheory Silmaril.Formats.Tokenization

/-- The two-token signature: `false` = "lo", `true` = "hi". -/
def twoSig : Sig := { Token := Bool }

/-- The two-token family: each `Bool` token has a fixed two-byte spelling. -/
def twoFamily : Family Bool
  | false, bs => bs = [0x6C, 0x6F]   -- "lo"
  | true,  bs => bs = [0x68, 0x69]   -- "hi"

/-- The two-token model. -/
def twoModel : Model twoSig := { family := twoFamily }

/-- The sentence `⟨[false, true], [0x6C, 0x6F, 0x68, 0x69]⟩` = "lo" followed by "hi". -/
def twoSen : Sen twoSig := ([false, true], [0x6C, 0x6F, 0x68, 0x69])

/-- **Satisfaction check**: `twoModel` satisfies `twoSen`.

Proof: provide explicit witnesses for each `lift` existential.
- Outer: `head = [0x6C, 0x6F]` certifies `false`; `tail = [0x68, 0x69]` is the remainder.
- Inner: `head' = [0x68, 0x69]` certifies `true`; `tail' = []` is the empty remainder.
All byte equalities hold by definitional reduction (`++` on concrete lists). -/
example : Sat twoModel twoSen :=
  ⟨[0x6C, 0x6F], [0x68, 0x69], rfl, ⟨[0x68, 0x69], [], rfl, rfl, rfl⟩, rfl⟩

/-- **Negation check**: the sentence with swapped bytes is *not* satisfied.

The bytes `[0x68, 0x69, 0x6C, 0x6F]` ("hi" then "lo") cannot spell `[false, true]` ("lo" then
"hi") — the first token `false` requires bytes starting with `0x6C`, not `0x68`. -/
example : ¬ Sat twoModel ([false, true], [0x68, 0x69, 0x6C, 0x6F]) := by
  intro ⟨head, tail, h1, _, h3⟩
  -- h1 : twoFamily false head, which is definitionally `head = [0x6C, 0x6F]`
  change head = [0x6C, 0x6F] at h1
  subst h1
  -- h3 : [0x68, 0x69, 0x6C, 0x6F] = [0x6C, 0x6F] ++ tail
  -- this requires 0x68 = 0x6C, which is false
  simp at h3

/-- A renaming: identity on `Bool`.  Sentence translation at the identity is the identity. -/
example : Sen.map (𝟙 twoSig) twoSen = twoSen := Sen.map_id twoSen

end Silmaril.Formats.Tokenization.Inst.Examples
