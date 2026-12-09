module

public import Silmaril.Formats.Compression.Lossless.Institution.Defs
public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Defs

/-! # The named measured compression institution

The **named variant**: over the name-set signatures of the named lawful
families (`Inst.Sig`), with the plaintext type `α` fixed and the plaintext
measure carried in each sentence. It is not the measured-carrier institution,
whose signatures are a carrier with a measure (`α` with `size`) and whose
morphisms are measure-preserving maps. That one is a separate module.

- **Models** (`MModel α A`): a named lawful family together with a
  deterministic partial encoder for each name that is sound for that code
  (`EncoderSound`). `TModel α A` is the total variant, with total encoders.
- **Sentences** (`MSen α A`): `(n, μ, p, q)` asserts that name `n`'s encoder
  compresses the measured law `μ` strictly below `p / q`. This is the
  aggregate ratio of expectations `Σ w·|enc x| / Σ w·size x` (`AggregateBelow`,
  which requires `0 < q`),
  not an expectation of pointwise ratios. Coverage is required on
  positive-weight entries, and the denominator must be positive.
  `compresses n μ` is the `< 1` sentence `(n, μ, 1, 1)`.
- **Translation** renames the name. **Reduct** precomposes codes, encoders and
  their soundness. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Inst

open CategoryTheory
open Silmaril.Formats.Compression.Lossless.Analysis

/-- A named lawful family with sound deterministic partial encoders. -/
structure MModel (α : Type) (A : Sig) : Type 1 where
  code : A.Name → Lossless α
  enc : A.Name → α → Option Bytes
  sound : ∀ n, EncoderSound (code n).rel (enc n)

/-- The total variant: total encoders. -/
structure TModel (α : Type) (A : Sig) : Type 1 where
  code : A.Name → Lossless α
  enc : A.Name → α → Bytes
  sound : ∀ n x, (code n).rel (enc n x) x

/-- A total model as a partial one. -/
def TModel.toMModel {α : Type} {A : Sig} (T : TModel α A) : MModel α A :=
  ⟨T.code, fun n x => some (T.enc n x), fun n x _ h => Option.some.inj h ▸ T.sound n x⟩

/-- Forget the encoders. -/
def MModel.toModel {α : Type} {A : Sig} (M : MModel α A) : Model α A := ⟨M.code⟩

/-- Reduct along a renaming. -/
def MModel.reduct {α : Type} {A B : Sig} (σ : A ⟶ B) (M : MModel α B) : MModel α A :=
  ⟨M.code ∘ σ.rename, M.enc ∘ σ.rename, fun n => M.sound (σ.rename n)⟩

/-- Reduct of a total model. -/
def TModel.reduct {α : Type} {A B : Sig} (σ : A ⟶ B) (T : TModel α B) : TModel α A :=
  ⟨T.code ∘ σ.rename, T.enc ∘ σ.rename, fun n => T.sound (σ.rename n)⟩

/-- Sentences: a name, a measured law, and a strict bound `p / q`. -/
abbrev MSen (α : Type) (A : Sig) := A.Name × Measured α × Nat × Nat

/-- The `< 1` sentence: name `n` compresses `μ`. -/
abbrev compresses {α : Type} {A : Sig} (n : A.Name) (μ : Measured α) : MSen α A := (n, μ, 1, 1)

/-- Translation renames the name. -/
def MSen.map {α : Type} {A B : Sig} (σ : A ⟶ B) (φ : MSen α A) : MSen α B := (σ.rename φ.1, φ.2)

/-- Satisfaction: the named encoder meets the strict aggregate bound. -/
def MSat {α : Type} {A : Sig} (M : MModel α A) (φ : MSen α A) : Prop := φ.2.1.Below (M.enc φ.1) φ.2.2.1 φ.2.2.2

/-- Satisfaction in the total variant. -/
def TSat {α : Type} {A : Sig} (T : TModel α A) (φ : MSen α A) : Prop := φ.2.1.BelowTotal (T.enc φ.1) φ.2.2.1 φ.2.2.2

end Silmaril.Formats.Compression.Lossless.Inst
