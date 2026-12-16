module

public import Silmaril.Dwarf.Line.Attribution.Defs
import Silmaril.Proofs.Dwarf.Line.Attribution

/-! # Concrete source coordinates and exact compiler-ID lookup -/

public section
namespace Silmaril.Dwarf.Line.Attribution

variable {h : History} {image : Image} {start : Nat} {ut : UnitTable} {obs : Inputs}

/-- Both primary policies require the complete numbered inventory. -/
theorem inventory_sound (w : Witnessed h image (image.id start) obs) {primary4 : Option Nat}
    (ok : inventory ut obs primary4 = true) :
    Inventory ut h image start obs.invocation primary4 ∧ AllReads ut h obs.invocation :=
  Proofs.Dwarf.Line.Attribution.inventory_sound w ok

/-- Sound at the requested precision. The file, line and requested column
come from the selected DIE in the identified CU. -/
theorem point_sound (w : Witnessed h image (image.id start) obs)
    (files : AllReads ut h obs.invocation)
    {anchor : Bindings.Anchor} {policy : Bindings.FilePolicy} {precise : Bool} {p : Point}
    (ok : point ut obs anchor policy precise = .ok p) :
    p.anchor = anchor ∧ p.column.isSome = precise ∧ Describes ut h obs.invocation policy p :=
  Proofs.Dwarf.Line.Attribution.point_sound w files ok

/-- Exact membership, including all overlapping intervals and line-zero rows. -/
theorem lookup_exact (w : Witnessed h image (image.id start) obs)
    (files : AllReads ut h obs.invocation) {pc : PC} {xs : List (Option Mark)}
    (ok : lookup ut obs pc = .ok xs) :
    ut.table.header.acceptsPC pc ∧ ∀ x, x ∈ xs ↔ At ut h obs.invocation pc x :=
  Proofs.Dwarf.Line.Attribution.lookup_exact w files ok

/-- From actual section bytes to all independently requested DIE points
and full agreement over the compiler's operation domain. -/
theorem check_sound {o : Origin} {sample : Samples} (e : Evidence o image start obs sample)
    (ok : check image start obs sample = .ok ut) :
    Correct o image start ut obs.invocation sample.policy sample.primary4 :=
  Proofs.Dwarf.Line.Attribution.check_sound e ok

end Silmaril.Dwarf.Line.Attribution
