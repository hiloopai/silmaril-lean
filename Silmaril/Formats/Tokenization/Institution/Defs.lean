module

public import Silmaril.Formats.Tokenization.Defs
public import Silmaril.Logic.Institution.Basic
public import Mathlib.CategoryTheory.Discrete.Basic

@[expose] public section

/-!
# The tokenizer institution — definitions

An institution (`Silmaril.Logic.Institution`: a functor `Sig ⥤ Room`) over token signatures.

| institution component | here |
| --- | --- |
| signatures | `Sig`: a type of token kinds |
| signature morphisms | `Sig.Hom`: token renamings (plain functions) |
| sentences | `Sen Σ = List Σ.Token × Bytes`: a finite token sequence *together with* the exact byte spelling the sentence asserts |
| sentence translation | `Sen.map σ ⟨tokens, bs⟩ = ⟨tokens.map σ.rename, bs⟩` — rename tokens, preserve the byte string |
| models | `Model Σ`: a `Family Σ.Token` wrapped as a structure (discrete) |
| model reduct | `Model.reduct σ M`: precompose the family with `σ.rename` |
| satisfaction | `Sat M ⟨tokens, bs⟩ = Tokenization.lift M.family tokens bs` — the model certifies that `bs` spells out `tokens` |

**Exact-byte semantics.** A sentence carries its own byte representation: `⟨tokens, bs⟩` is
accepted by model `M` iff `Tokenization.lift M.family tokens bs`. This is a *pointwise* check
at the specific byte string `bs`; it distinguishes sentences that share token sequences but
assert different byte spellings. An existential (`∃ bs, lift M.family tokens bs`) would
conflate all byte spellings of a token sequence and lose the ability to compare spellings.

**Discrete models.** The category of models at each signature is the discrete category on
`Model Σ`; two models are equal or unrelated. This matches `Silmaril.Automata.Inst` and
suffices for all sentence-level reasoning. Richer morphisms (e.g. denotation inclusion) can
be added as a separate layer without disturbing the institution.

**Reduct by precomposition.** `Model.reduct σ M` replaces each token `a : A.Token` with the
byte-spellings that `M.family` assigns to `σ.rename a`. This is contravariant: morphisms of
`Sig` act on models contravariantly.

See `Silmaril.Formats.Tokenization.Institution.Thms` for the institution functor, the
satisfaction condition, and the pi-institution entailment system.
-/

namespace Silmaril.Formats.Tokenization.Inst

open CategoryTheory Silmaril.Formats.Tokenization

/-- A signature: a type of token kinds. -/
structure Sig where
  Token : Type

/-- A signature morphism: a renaming of token kinds. -/
@[ext] structure Sig.Hom (A B : Sig) where
  rename : A.Token → B.Token

instance : Category Sig where
  Hom := Sig.Hom
  id _ := ⟨id⟩
  comp σ τ := ⟨τ.rename ∘ σ.rename⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Sentences: a finite token sequence paired with the exact byte string the sentence asserts.

The byte component is part of the sentence, not a consequence of satisfaction — the sentence
`⟨tokens, bs⟩` claims that `bs` is a valid spelling of `tokens`. Two sentences sharing a
token sequence but asserting different byte strings are distinct. -/
abbrev Sen (A : Sig) := List A.Token × Bytes

/-- Sentence translation: rename the token sequence, preserve the byte string.

Preservation of the byte string is correct: the sentence asserts a specific byte representation,
and that claim should travel unchanged to the target signature. The renamed tokens must still
spell out the same bytes under the target model. -/
def Sen.map {A B : Sig} (σ : A ⟶ B) (φ : Sen A) : Sen B := ⟨φ.1.map σ.rename, φ.2⟩

/-- A tokenization model at signature `A`: a `Family` assigning each token its admitted byte
spellings.

We wrap the family in a structure so the model type is in `Type 1`, matching the convention
of discrete-category institutions in this library (see `Silmaril.Automata.Inst`). -/
structure Model (A : Sig) : Type 1 where
  family : Family A.Token

/-- Satisfaction: the model certifies that the sentence's byte string spells out its token
sequence. `Sat M ⟨tokens, bs⟩` holds iff `Tokenization.lift M.family tokens bs`. -/
def Sat {A : Sig} (M : Model A) (φ : Sen A) : Prop := lift M.family φ.1 φ.2

/-- Reduct of a model along a signature morphism: precompose the family with the renaming. -/
def Model.reduct {A B : Sig} (σ : A ⟶ B) (M : Model B) : Model A :=
  ⟨M.family ∘ σ.rename⟩

end Silmaril.Formats.Tokenization.Inst
