module

public import Silmaril.Data.Layout.Relations.Defs
import Silmaril.Proofs.Data.Layout.Relations.Soundness

public section

namespace Silmaril.Data.Layout.Relations

theorem structuralCheck_sound {names : Names} {a b : Ty}
    (h : structuralCheck names a b = true) : Structural names a b :=
  Proofs.Data.Layout.Relations.structuralCheck_sound h

theorem layout_sound {p : AbiProfile} {t : Ty} {l : ObjectLayout}
    (h : layout p t = some l) : LaysOut p t l :=
  Proofs.Data.Layout.Relations.layout_sound h

theorem layoutCheck_sound {p q : AbiProfile} {a b : Ty}
    (h : layoutCheck p q a b = true) : LayoutRelated p q a b :=
  Proofs.Data.Layout.Relations.layoutCheck_sound h

/-- An accepted pair has a structural derivation and, for each supplied profile pair,
a common observation with two layout derivations. -/
theorem checkProfiles_sound {names : Names} {pairs : List (AbiProfile × AbiProfile)} {a b : Ty}
    (h : checkProfiles names pairs a b = true) :
    pairs ≠ [] ∧ Structural names a b ∧ ∀ pair ∈ pairs, LayoutRelated pair.1 pair.2 a b :=
  Proofs.Data.Layout.Relations.checkProfiles_sound h

theorem mem_directPadding {o : Observation} {byte : Nat} :
    byte ∈ o.directPadding ↔ o.IsDirectPadding byte :=
  Proofs.Data.Layout.Relations.mem_directPadding

theorem struct_tail_is_padding {members : List ObjectLayout} {byte : Nat}
    (hp : ∀ s ∈ members.map (·.root.shape), 0 < s.align)
    (lo : placeEnd 0 (members.map (·.root.shape)) ≤ byte)
    (hi : byte < (ObjectLayout.record .struct members).root.shape.size) :
    (ObjectLayout.record .struct members).root.IsDirectPadding byte :=
  Proofs.Data.Layout.Relations.struct_tail_is_padding hp lo hi

/-- Union padding is the rounding after the largest member's extent. -/
theorem union_directPadding_iff {members : List ObjectLayout} {byte : Nat} :
    (ObjectLayout.record .union members).root.IsDirectPadding byte ↔
      maxSize (members.map (·.root.shape)) ≤ byte ∧
        byte < (ObjectLayout.record .union members).root.shape.size :=
  Proofs.Data.Layout.Relations.union_directPadding_iff

end Silmaril.Data.Layout.Relations
