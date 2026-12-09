module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs

/-! # Reindexing lossless relations along plaintext maps

For `f : α → β`, stored bytes stay fixed and only the plaintext moves:

- `push f R` (existential fibre): `stored` denotes `y` when it denotes some
  `x` under `R` with `f x = y`;
- `pull f S`: `stored` denotes `x` when it denotes `f x` under `S`;
- `Preserves f R S`: `f` carries every `R`-pair to an `S`-pair with the same
  stored bytes. These are the morphisms of `Lossless.Coded`.

`push f` preserves lawfulness for every `f`. `pull f` does not in general: a
non-injective `f` makes distinct plaintexts share stored bytes
(`Thms.pull_not_lawful`). `push f ⊣ pull f` holds on all relations, not on
lawful ones. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Rel

universe u v

variable {α : Type u} {β : Type v}

/-- Pushforward along `f`: the existential fibre. -/
def push (f : α → β) (R : Rel α) : Rel β := fun stored y => ∃ x, R stored x ∧ f x = y

/-- Pullback along `f`. -/
def pull (f : α → β) (S : Rel β) : Rel α := fun stored x => S stored (f x)

/-- `f` carries every `R`-pair to an `S`-pair with the same stored bytes. -/
def Preserves (f : α → β) (R : Rel α) (S : Rel β) : Prop := ∀ stored x, R stored x → S stored (f x)

end Silmaril.Formats.Compression.Lossless.Rel
