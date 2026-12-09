module

public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Defs

/-! # Ratio distributions: the finite discrete pushforward

A relation alone has no ratio distribution: one plaintext may have many
encodings, or none. This first slice fixes the missing data explicitly:

- a **deterministic encoder** `enc : α → Option Bytes` (`none` is failure);
- a **finite plaintext law** `Law α`: support points with natural-number
  weights (unnormalized; probabilities are weight / `total`);
- a **plaintext measure**.

Each point is pushed to an `Outcome`: `failed` when the encoder fails,
`zeroMeasure` when it succeeds on a plaintext of measure zero (no ratio), and
`ratio r` otherwise. Failure and zero measure are separate outcomes and are
never merged into a numeric ratio.

Conditional distributions over several encodings (a kernel from plaintexts to
weighted encodings) are not covered by this slice. Mathlib-free. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u v

/-- A finite weighted law: support points with natural-number weights. -/
abbrev Law (α : Type u) := List (α × Nat)

/-- What one plaintext contributes. -/
inductive Outcome where
  | failed
  | zeroMeasure
  | ratio (r : Rat)
  deriving DecidableEq

variable {α : Type u} {β : Type v}

/-- The outcome of encoding one plaintext. -/
def outcome (enc : α → Option Bytes) (measure : α → Nat) (x : α) : Outcome :=
  match enc x with
  | none => .failed
  | some stored =>
    match ratio measure stored x with
    | none => .zeroMeasure
    | some r => .ratio r

/-- Push a law forward along a map of its support. -/
def Law.map (f : α → β) (law : Law α) : Law β := List.map (fun p => (f p.1, p.2)) law

/-- The ratio distribution: the law of outcomes. -/
def ratioLaw (enc : α → Option Bytes) (measure : α → Nat) (law : Law α) : Law Outcome :=
  law.map (outcome enc measure)

/-- Total weight. -/
def Law.total (law : Law α) : Nat := (List.map (·.2) law).sum

/-- Weight of the points satisfying a decidable predicate. -/
def Law.mass (law : Law α) (P : α → Prop) [DecidablePred P] : Nat :=
  (List.map (fun p => if P p.1 then p.2 else 0) law).sum

/-- The encoder only produces encodings admitted by `R`. -/
def EncoderSound (R : Rel α) (enc : α → Option Bytes) : Prop := ∀ x stored, enc x = some stored → R stored x

end Silmaril.Formats.Compression.Lossless.Analysis
