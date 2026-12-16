module

public import Silmaril.Prelude.CReflect.Typed
import Silmaril.Prelude.CReflect.Thms

/-! # Reconstruct a record placement using its selected field providers -/

@[expose] public section
namespace Silmaril.ValueFamily.CStruct

open CReflect
variable {ι : Type} {s : Slots} {t : LayoutTree.Tree ι} {p : Profile}

/-- The declaration order and direct-member packing belong to the record. -/
def providerPlacement (r : FieldProviders p ι s) (packed : Bool) : CLayout.Layout s.count :=
  CLayout.aggregate .struct packed fun j => (r (s.fromFin j)).layout

theorem providerPlacement_eq (g : Group .struct s t) (r : FieldProviders p ι s)
    (h : ∀ i, (r i).matches (g.member i)) : providerPlacement r g.packed = g.placement := by
  apply congrArg (CLayout.aggregate .struct g.packed)
  funext j
  simpa [Group.member, s.to_from] using (h (s.fromFin j)).layout_eq.symm

theorem providerPlacement_layout (g : Group .struct s t) (r : FieldProviders p ι s)
    (h : ∀ i, (r i).matches (g.member i)) : (providerPlacement r g.packed).field = t.layout := by
  rw [providerPlacement_eq g r h, g.layout_eq]

end Silmaril.ValueFamily.CStruct
