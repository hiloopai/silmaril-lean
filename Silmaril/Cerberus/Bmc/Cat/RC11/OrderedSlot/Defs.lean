module

public import Silmaril.Cerberus.Bmc.Cat.RC11.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.Cat.RC11

variable {n : Nat}

/-- Base obligations for the one-slot fragment, independent of CAT acceptance.
Rank is the event's `Fin` index in the chosen order (including initialization).
There are no mixed RMW events. Total co applies to all active writes here
because the fragment places them on one location. -/
structure OrderedSlot (η : Env n) : Prop where
  order : ∀ {a b}, η.active a = true → η.active b = true → a < b → (matrix η "sb").Holds a b
  disjoint : ∀ {i}, η.active i = true → η.set .r i = true → η.set .w i = false
  coTotal : ∀ {a b}, η.active a = true → η.active b = true → η.set .w a = true → η.set .w b = true →
    a ≠ b → η.rel .co a b = true ∨ η.rel .co b a = true

/-- Base RF typing and existence at this active read. This requires neither
expected source, uniqueness, nor agreement with the sequential values. -/
structure ReadSources (η : Env n) (r : Fin n) : Prop where
  active : η.active r = true
  read : η.set .r r = true
  existsSource : ∃ w, η.rel .rf w r = true
  writeSource : ∀ {w}, η.rel .rf w r = true → η.active w = true ∧ η.set .w w = true

/-- A latest write is a strictly earlier active write with no active write
between it and the read. Inactive source alternatives are ignored. -/
structure LatestWrite (η : Env n) (r w : Fin n) : Prop where
  active : η.active w = true
  write : η.set .w w = true
  prior : w < r
  noIntervening : ∀ {j}, η.active j = true → η.set .w j = true → w < j → j < r → False

end Silmaril.Cerberus.Bmc.Cat.RC11
