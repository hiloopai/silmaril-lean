module

public import Silmaril.Formats.Tokenization.Institution.Defs

/-! Proofs for the tokenizer institution, used by
`Silmaril.Formats.Tokenization.Institution.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Tokenization

open Silmaril.Formats.Tokenization Silmaril.Formats.Tokenization.Inst

/-- `lift` commutes with sentence translation: spelling out the renamed sequence under `M`
equals spelling out the original sequence under the precomposed model. -/
theorem lift_map {A B : Sig} (σ : A ⟶ B) (M : Model B) :
    ∀ (tokens : List A.Token) (bs : Bytes),
    lift M.family (tokens.map σ.rename) bs ↔ lift (M.family ∘ σ.rename) tokens bs := by
  intro tokens
  induction tokens with
  | nil =>
    -- Both sides reduce to `bs = []` by the nil case of `lift`.
    intro bs
    exact Iff.rfl
  | cons h t ih =>
    -- After `List.map_cons`, both sides unfold to existentials differing only in
    -- the recursive `lift` call, which the IH equates.
    intro bs
    constructor
    · rintro ⟨head, tail, h1, h2, h3⟩
      exact ⟨head, tail, h1, (ih tail).mp h2, h3⟩
    · rintro ⟨head, tail, h1, h2, h3⟩
      exact ⟨head, tail, h1, (ih tail).mpr h2, h3⟩

end Silmaril.Proofs.Formats.Tokenization
