module

public import Silmaril.Formats.Tokenization.Vocabulary.Restriction.Defs
public import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms
import Silmaril.Proofs.Formats.Tokenization.Vocabulary.Restriction

public section

namespace Silmaril.Formats.Tokenization.Vocabulary

open CategoryTheory

namespace Compiled

theorem Included.refl (v : Compiled) : v.Included v := fun ⦃_ _⦄ h => h

theorem Included.trans {u v w : Compiled} (h : u.Included v) (k : v.Included w) :
    u.Included w := fun ⦃_ _⦄ found => k (h found)

@[simp] theorem inclusionHom_fn {small large : Compiled} (kind : Kind)
    (h : small.Included large) : (inclusionHom kind h).fn = embed h := rfl

@[simp] theorem inclusionHom_refl (v : Compiled) (kind : Kind) :
    inclusionHom kind (Included.refl v) = 𝟙 (v.tokenFamObj kind) := by
  apply TokenFamObj.Hom.ext
  funext id
  exact Subtype.ext rfl

theorem inclusionHom_trans {u v w : Compiled} (kind : Kind)
    (h : u.Included v) (k : v.Included w) :
    inclusionHom kind (h.trans k) = inclusionHom kind h ≫ inclusionHom kind k := by
  apply TokenFamObj.Hom.ext
  funext id
  exact Subtype.ext rfl

/-- A mapped list of pieces parses exactly when the original list does. -/
theorem parse_embed_iff {small large : Compiled} (h : small.Included large)
    {pieces : List (Piece small.Id)} {input : Bytes} :
    large.Parse (pieces.map (Piece.map (embed h))) input ↔ small.Parse pieces input :=
  Proofs.Formats.Tokenization.Vocabulary.Restriction.parse_embed_iff h

end Compiled

namespace Restriction

variable {ambient : Catalog} {r s : Restriction ambient} {id : ambient.Id}

@[simp] theorem mem_sup : id ∈ r ⊔ s ↔ id ∈ r ∨ id ∈ s := Iff.rfl

@[simp] theorem mem_inf : id ∈ r ⊓ s ↔ id ∈ r ∧ id ∈ s := Iff.rfl

@[simp] theorem mem_top : id ∈ (⊤ : Restriction ambient) := trivial

@[simp] theorem not_mem_bot : id ∉ (⊥ : Restriction ambient) := nofun

/-- Compiling a selection preserves each selected row, with its original ID. -/
theorem row?_compile_iff [DecidablePred (· ∈ r)] {n : Nat} {row : Row} :
    r.compile.row? n = some row ↔ ambient.row? n = some row ∧
      ∃ id, ambient.create? n = some id ∧ id ∈ r :=
  Proofs.Formats.Tokenization.Vocabulary.Restriction.row?_compile_iff

/-- The lattice order coincides with the existing notion of compiled row inclusion. -/
theorem compile_included_iff [DecidablePred (· ∈ r)] [DecidablePred (· ∈ s)] :
    r.compile.Included s.compile ↔ r ≤ s :=
  Proofs.Formats.Tokenization.Vocabulary.Restriction.compile_included_iff

theorem compile_included (r : Restriction ambient) [DecidablePred (· ∈ r)] :
    r.compile.Included (Compiled.compile ambient) :=
  fun ⦃_ _⦄ found => (row?_compile_iff.mp found).1

variable {pieces : List (Piece ambient.Id)} {input : Bytes}

/-- The meet keeps exactly the segmentations admitted by both restrictions
with the same sequence of ambient pieces. -/
theorem parse_inf_iff : (r ⊓ s).Parse pieces input ↔ r.Parse pieces input ∧ s.Parse pieces input :=
  ⟨fun ⟨parsed, keep⟩ => ⟨⟨parsed, fun p hp => (keep p hp).1⟩,
    ⟨parsed, fun p hp => (keep p hp).2⟩⟩,
   fun ⟨⟨parsed, left⟩, ⟨_, right⟩⟩ => ⟨parsed, fun p hp => ⟨left p hp, right p hp⟩⟩⟩

/-- A parse of the join can choose a side separately at each piece. -/
theorem parse_sup_iff : (r ⊔ s).Parse pieces input ↔
    (Compiled.compile ambient).Parse pieces input ∧
      ∀ p ∈ pieces, p.id ∈ r ∨ p.id ∈ s := Iff.rfl

/-- The parses of the compiled restriction, mapped into the ambient catalog,
are exactly the ambient parses whose piece IDs are selected. -/
theorem parse_compile_iff [DecidablePred (· ∈ r)] :
    (∃ source, r.compile.Parse source input ∧
      source.map (Piece.map (Compiled.embed r.compile_included)) = pieces) ↔ r.Parse pieces input :=
  Proofs.Formats.Tokenization.Vocabulary.Restriction.parse_compile_iff r.compile_included

end Restriction

end Silmaril.Formats.Tokenization.Vocabulary
