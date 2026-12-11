module

public import Silmaril.Formats.Sqlite.BTree.Rooted.Defs
public import Silmaril.Prelude.Pages.Read.Thms
import Silmaril.Proofs.Formats.Sqlite.BTree.Rooted.Unique

public section
namespace Silmaril.Formats.Sqlite.BTree.Rooted

open Wire.Tree

theorem linksOk_iff (tree : PhysicalTree) : linksOk tree = true ↔ Linked tree :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Rooted.linksOk_iff tree

/-- A checked layout needs page provenance to become a source-bound tree. -/
theorem Layout.assembles {root a atPage} (h : Layout root a)
    (reads : ∀ p ∈ a.tree.pagesEvidence, atPage p.number p) :
    Assembles atPage root (fun n => n ∈ footprint a.tree) a :=
  ⟨h, reads, fun _ => Iff.rfl⟩

/-- B-tree pages and spilled payload pages cannot alias each other. -/
theorem Layout.no_alias {root a} (h : Layout root a) {n : Nat} (page : n ∈ a.tree.pages) :
    n ∉ a.overflowClaims.flatMap (·.pages) := by
  rw [h.chains]
  exact fun spill => (List.nodup_append.mp h.distinct).2.2 n page n spill rfl

/-- Agreement is needed only at common IDs. It must include the
reconstructed payload, even if that payload crosses several pages. -/
theorem Assembles.eq_of_agree {left right root covered other a b}
    (ha : Assembles left root covered a) (hb : Assembles right root other b)
    (agree : ∀ n, covered n → other n → ∀ p q, left n p → right n q → p = q) :
    a = b ∧ ∀ n, covered n ↔ other n :=
  Silmaril.Proofs.Formats.Sqlite.BTree.Rooted.assembles_eq ha hb agree

/-- Fix the same decoder, including geometry, role and all external
parameters. Its input observes page identity and overflow page bytes. -/
theorem Assembles.eq_of_equiv {decode : PageRead → Nat → Option PageEvidence}
    {r s : PageRead} (same : PageRead.Equiv r s) {root covered other a b}
    (ha : Assembles (fun n p => decode r n = some p) root covered a)
    (hb : Assembles (fun n p => decode s n = some p) root other b) :
    a = b ∧ ∀ n, covered n ↔ other n := by
  rw [same.transport decode] at ha
  exact ha.eq_of_agree hb (fun _ _ _ _ _ x y => Option.some.inj (x.symm.trans y))

end Silmaril.Formats.Sqlite.BTree.Rooted
