module

public import Silmaril.Formats.Compression.Lossless.Morphism.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Morphism

/-! Identity, composition and transport laws for codec-table morphisms, the
fixed-name order as identity-renaming morphisms, and the pure-renaming subcategory. -/

public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

/-- The identity renaming is a morphism. -/
theorem hom_id {Id : Type} (t : Table α Id) : Hom t t id := by
  apply Proofs.Formats.Compression.Lossless.Morphism.hom_id <;> assumption

/-- Morphisms compose. -/
theorem hom_comp {Id Id' Id'' : Type} {t : Table α Id} {u : Table α Id'} {v : Table α Id''}
    {f : Id → Id'} {g : Id' → Id''} (tu : Hom t u f) (uv : Hom u v g) : Hom t v (g ∘ f) := by
  apply Proofs.Formats.Compression.Lossless.Morphism.hom_comp <;> assumption

/-- Identity-renaming morphisms are exactly the fixed-name order. -/
theorem hom_id_iff_le {Id : Type} {t u : Table α Id} : Hom t u id ↔ t.le u := by
  apply Proofs.Formats.Compression.Lossless.Morphism.hom_id_iff_le <;> assumption

/-- Decoding is transported along morphisms. -/
theorem hom_decodes {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) {id : Id} {s : Bytes} {p : α} (h : t.Decodes id s p) :
    u.Decodes (f id) s p := by
  apply Proofs.Formats.Compression.Lossless.Morphism.hom_decodes <;> assumption

/-- Bound ids stay bound under renaming. -/
theorem hom_bound {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) {id : Id} (bound : t.Bound id) : u.Bound (f id) := by
  apply Proofs.Formats.Compression.Lossless.Morphism.hom_bound <;> assumption

/-- Interpretation is monotone along morphisms. -/
theorem hom_interpret {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) (id : Id) : (t.interpret id).le (u.interpret (f id)) := by
  apply Proofs.Formats.Compression.Lossless.Morphism.hom_interpret <;> assumption

/-- Encodability is transported along morphisms. -/
theorem hom_encodable {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (hom : Hom t u f) {id : Id} {size : α → Nat} {n : Nat} (h : t.EncodableWithin id size n) :
    u.EncodableWithin (f id) size n := by
  apply Proofs.Formats.Compression.Lossless.Morphism.hom_encodable <;> assumption

/-- Pure renamings are morphisms. -/
theorem renaming_hom {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (r : Renaming t u f) : Hom t u f := by
  apply Proofs.Formats.Compression.Lossless.Morphism.renaming_hom <;> assumption

/-- The identity is a pure renaming. -/
theorem renaming_id {Id : Type} (t : Table α Id) : Renaming t t id := by
  apply Proofs.Formats.Compression.Lossless.Morphism.renaming_id <;> assumption

/-- Pure renamings compose. -/
theorem renaming_comp {Id Id' Id'' : Type} {t : Table α Id} {u : Table α Id'} {v : Table α Id''}
    {f : Id → Id'} {g : Id' → Id''} (tu : Renaming t u f) (uv : Renaming u v g) :
    Renaming t v (g ∘ f) := by
  apply Proofs.Formats.Compression.Lossless.Morphism.renaming_comp <;> assumption

/-- A pure renaming preserves decoding exactly. -/
theorem renaming_decodes_iff {Id Id' : Type} {t : Table α Id} {u : Table α Id'} {f : Id → Id'}
    (r : Renaming t u f) {id : Id} {s : Bytes} {p : α} :
    u.Decodes (f id) s p ↔ t.Decodes id s p := by
  apply Proofs.Formats.Compression.Lossless.Morphism.renaming_decodes_iff <;> assumption

end Silmaril.Formats.Compression.Lossless
