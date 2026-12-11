module

public import Silmaril.Formats.Sqlite.BTree.Rooted.Image.Defs
public import Silmaril.Formats.Sqlite.BTree.Rooted.Thms
public import Silmaril.Prelude.Recognizer.Defs
import Silmaril.Proofs.Formats.Sqlite.BTree.Rooted.Image.Replay

public section
namespace Silmaril.Formats.Sqlite.BTree.Rooted

open Wire.Tree

/-- Local layout supplies the positive usable content required by the
overflow reader. Neither direction assumes assembly succeeded. -/
theorem imageEvidence?_iff {image : File.Image} {n : Nat} {p : PageEvidence} :
    imageEvidence? image n = some p ↔ ImagePageAt image n p :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Rooted.Image.replay

theorem ImagePageAt.unique {image n p q} (hp : ImagePageAt image n p)
    (hq : ImagePageAt image n q) : p = q :=
  Option.some.inj ((imageEvidence?_iff.mpr hp).symm.trans (imageEvidence?_iff.mpr hq))

/-- With the canonical footprint, replay decides the entire relation on
a supplied assembly. It does not search for a candidate. -/
theorem checkImage_iff {image root a} :
    checkImage image root a = true ↔
      Assembles (ImagePageAt image) root (fun n => n ∈ footprint a.tree) a := by
  simp only [checkImage, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, imageEvidence?_iff]
  exact ⟨fun ⟨layout, reads⟩ => layout.assembles reads, fun h => ⟨h.toLayout, h.reads⟩⟩

/-- Equal root and fixed source determine all annotations and covered IDs,
even for candidates supplied by different traversal algorithms. -/
theorem Assembles.image_unique {image root covered other a b}
    (ha : Assembles (ImagePageAt image) root covered a)
    (hb : Assembles (ImagePageAt image) root other b) :
    a = b ∧ ∀ n, covered n ↔ other n :=
  ha.eq_of_agree hb (fun _ _ _ _ _ p q => p.unique q)

/-- Envelope for narrower recognizer profiles. Forgetting the supplied
coverage predicate preserves functionality at each root. -/
theorem image_functional (image : File.Image) :
    Recognizer.FunctionalOn (fun _ => True)
      (fun root a => ∃ covered, Assembles (ImagePageAt image) root covered a) := by
  rintro root a b _ ⟨_, ha⟩ ⟨_, hb⟩
  exact (ha.image_unique hb).1

end Silmaril.Formats.Sqlite.BTree.Rooted
