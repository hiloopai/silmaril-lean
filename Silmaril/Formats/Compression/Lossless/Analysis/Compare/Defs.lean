module

public import Silmaril.Formats.Compression.Lossless.Analysis.Law.Defs
public import Silmaril.Formats.Compression.Lossless.Analysis.Length.Defs

/-! # Which code compresses better

Two different questions, with different data:

1. **Realized comparison.** Compare the encodings two codecs actually produce
   for the same plaintext. A relation does not fix which encoding is
   produced, so the data is an explicit **joint law** (`JointLaw`): weighted
   triples `(x, first, second)` with one optional encoding from each codec for
   the same `x`. `none` means that codec produced nothing. `Supported R S`
   says every given encoding is admitted by its codec.
2. **Intrinsic comparison.** Compare the best possible lengths
   (`minLength`) of the two codes for each plaintext. Only a law on
   plaintexts is needed.

Missing encodings need an explicit `MissingPolicy`:
- `undefined`: any comparison with a missing side is `undefined`;
- `presentWins`: a present encoding beats a missing one, and two missing sides
  are `undefined`.

Probabilities are mass divided by total weight, as an `Option Rat` that is
`none` exactly when the total weight is zero. This includes a nonempty law
whose entries all have weight zero. Mathlib-free. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

/-- The result of comparing two codecs on one plaintext. -/
inductive Comparison where
  | firstBetter
  | secondBetter
  | tie
  | undefined
  deriving DecidableEq

/-- Exchange the roles of the two codecs. -/
def Comparison.swap : Comparison → Comparison
  | .firstBetter => .secondBetter
  | .secondBetter => .firstBetter
  | c => c

/-- What to do when a side has no encoding. -/
inductive MissingPolicy where
  | undefined
  | presentWins
  deriving DecidableEq

/-- Compare two optional lengths under a policy. Shorter is better. -/
def compareLengths (policy : MissingPolicy) : Option Nat → Option Nat → Comparison
  | some a, some b => if a < b then .firstBetter else if b < a then .secondBetter else .tie
  | some _, none => if policy = .presentWins then .firstBetter else .undefined
  | none, some _ => if policy = .presentWins then .secondBetter else .undefined
  | none, none => .undefined

/-- Weighted plaintexts with one optional encoding from each codec. -/
abbrev JointLaw (α : Type u) := Law (α × Option Bytes × Option Bytes)

/-- Every given encoding is admitted by its codec, for its plaintext. -/
def JointLaw.Supported (joint : JointLaw α) (R S : Rel α) : Prop :=
  ∀ p ∈ joint, (∀ s, p.1.2.1 = some s → R s p.1.1) ∧ (∀ s, p.1.2.2 = some s → S s p.1.1)

/-- The law of realized comparisons. -/
def realized (policy : MissingPolicy) (joint : JointLaw α) : Law Comparison :=
  joint.map fun t => compareLengths policy (t.2.1.map List.length) (t.2.2.map List.length)

/-- The law of intrinsic (best-length) comparisons. -/
noncomputable def intrinsic (policy : MissingPolicy) (R S : Rel α) (law : Law α) : Law Comparison :=
  law.map fun x => compareLengths policy (minLength R x) (minLength S x)

/-- Mass over total weight, `none` when the total weight is zero. -/
def Law.probability {β : Type u} (law : Law β) (P : β → Prop) [DecidablePred P] : Option Rat :=
  if law.total = 0 then none else some ((law.mass P : Rat) / (law.total : Rat))

end Silmaril.Formats.Compression.Lossless.Analysis
