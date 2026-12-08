module

public import Silmaril.Formats.Compression.Lossless.Defs

/-! Morphisms of codec tables: injective renaming, with added and widened bindings.

A morphism `t ⟶ u` along `rename : Id → Id'` is an injective renaming of ids
such that every binding of `t` reappears in `u` under the new name, bound to a
pointwise-wider extension (`Hom`). `u` may bind further ids, which adds
bindings. Morphisms compose, and the identity renaming gives the fixed-name
order `Table.le`.

`Renaming` is the narrower case: `u` binds exactly the renamed bindings of `t`,
with the same extensions, and nothing else. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

/-- A table morphism along an injective renaming: bindings are kept, renamed
and possibly widened; the target may add bindings. -/
def Hom {Id Id' : Type} (t : Table α Id) (u : Table α Id') (rename : Id → Id') : Prop :=
  Function.Injective rename ∧
    ∀ id e, t.lookup id = some e → ∃ f, u.lookup (rename id) = some f ∧ e.le f

/-- A pure renaming: `u` binds exactly the renamed bindings of `t`, unchanged. -/
def Renaming {Id Id' : Type} (t : Table α Id) (u : Table α Id') (rename : Id → Id') : Prop :=
  Function.Injective rename ∧ (∀ id, u.lookup (rename id) = t.lookup id) ∧
    ∀ id', u.Bound id' → ∃ id, rename id = id'

end Silmaril.Formats.Compression.Lossless
