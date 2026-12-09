module

public import Silmaril.Formats.Transport.Defs

/-!
# Pushing formats along a non-injective partial map

`pushPartialFunctor g : EncCat τ ⥤ EncCat σ` reads an outer value `s` as every
inner value `t` with `g t = some s`.  For a codec's encoder this is
`Codec.pushFormat`; it is also how formats move along a *normalizing* decoder,
such as reading JSON as DASL, where numerically equal spellings collide.

The functor is faithful (`Transport.Thms`).  It forgets parses of values outside
the domain of `g`, and it merges parses of values that `g` identifies.  So it is
full on exactly the formats that avoid both: `pushSupportedBy g` asks that every
spelling be in the domain of `g` and that spellings be invariant under the
decoder PER `PER.ofDecoder g`.  Laws: `Silmaril.Formats.Transport.Push.Thms`.
-/

@[expose] public section

namespace Silmaril.Formats.Transport

open CategoryTheory

/-- Formats supported on the domain of `g` and invariant under `g`'s identifications. -/
def pushSupportedBy {σ τ : Type} (g : τ → Option σ) : ObjectProperty (EncCat τ) :=
  fun X => (∀ t a, X.rel t a → ∃ s, g t = some s) ∧
    ∀ t t' a, X.rel t a → (PER.ofDecoder g).rel t t' → X.rel t' a

end Silmaril.Formats.Transport
