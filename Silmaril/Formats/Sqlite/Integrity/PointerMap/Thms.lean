module
public import Silmaril.Formats.Sqlite.Integrity.PointerMap.Defs
import Silmaril.Proofs.Formats.Sqlite.Integrity.PointerMap
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Formats.Sqlite.Integrity.PointerMap

theorem checkClaims_ok_iff (image : File.Image) (claims : Ownership.Claims) (edges : Edges) :
    checkClaims image claims edges = .ok () ↔ Agrees image claims edges :=
  Proofs.Formats.Sqlite.Integrity.PointerMap.checkClaims_ok_iff image claims edges

theorem pages_perm (claims : Ownership.Claims) (edges : Edges) (h : WellLinked claims edges) :
    ((expected claims edges).map Expected.page).Perm claims.pages :=
  Proofs.Formats.Sqlite.Integrity.PointerMap.pages_perm claims edges h

/-- Exactly one expected item per unreserved page, including the page-1
placeholder. Reserved map and lock pages contribute no items. -/
theorem Agrees.partition {image : File.Image} {claims : Ownership.Claims} {edges : Edges}
    (h : Agrees image claims edges) :
    ((expected claims edges).map Expected.page).Perm (Ownership.Frame.ofImage image).unreserved :=
  (pages_perm claims edges h.linked).trans ((Ownership.exact_iff_perm ..).mp h.exact)

theorem Agrees.entry_read {image : File.Image} {claims : Ownership.Claims} {edges : Edges}
    (h : Agrees image claims edges) {page : Nat} (p : page ∈ (Ownership.Frame.ofImage image).unreserved)
    (nonSchema : page ≠ 1) :
    ∃ e ∈ expected claims edges, e.page = page ∧ File.pointerEntry? image page = some e.entry := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (h.partition.mem_iff.mpr p)
  exact ⟨e, he, rfl, h.entries e he nonSchema⟩

end Silmaril.Formats.Sqlite.Integrity.PointerMap
