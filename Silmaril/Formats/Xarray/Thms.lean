module

public import Silmaril.Formats.Xarray.Defs

public section

namespace Silmaril.Formats.Xarray

universe u v w

variable {α : Type u} {label : Type w} {attr : Type v}

theorem Dataset.dimensionNames_nodup {dataset : Dataset α label attr} (h : dataset.valid = true) :
    (dataset.dimensions.map Axis.name).Nodup := by
  simp [Dataset.valid, Bool.and_eq_true, and_assoc] at h
  exact h.1

theorem Dataset.axisAlignsWith_of_alignsWith [DecidableEq label]
    {dataset ancestor : Dataset α label attr} {axis : Axis}
    (h : dataset.alignsWith ancestor = true) (member : axis ∈ dataset.dimensions) :
    dataset.axisAlignsWith ancestor axis = true :=
  List.all_eq_true.mp h axis member

theorem Dataset.extent_eq_of_axisAlignsWith [DecidableEq label]
    {dataset ancestor : Dataset α label attr} {axis : Axis} {extent : Nat}
    (h : dataset.axisAlignsWith ancestor axis = true)
    (shared : ancestor.extent? axis.name = some extent) : axis.extent = extent := by
  simp [Dataset.axisAlignsWith, shared] at h
  exact h.1

theorem Dataset.labels_eq_of_axisAlignsWith [DecidableEq label]
    {dataset ancestor : Dataset α label attr} {axis : Axis} {extent : Nat}
    {localIndex ancestorIndex : DimensionCoordinate label attr}
    (h : dataset.axisAlignsWith ancestor axis = true)
    (shared : ancestor.extent? axis.name = some extent)
    (localFound : dataset.index? axis.name = some localIndex)
    (ancestorFound : ancestor.index? axis.name = some ancestorIndex) :
    localIndex.labels = ancestorIndex.labels := by
  simp [Dataset.axisAlignsWith, shared, localFound, ancestorFound] at h
  exact h.2

theorem NodeScope.inheritedIndex?_eq_none_of_no_local_extent
    {scope : NodeScope α label attr} {name : String}
    (h : scope.localDataset.extent? name = none) : scope.inheritedIndex? name = none := by
  simp [NodeScope.inheritedIndex?, h]

theorem DataTree.lookup_root (dataset : Dataset α label attr)
    (children : List (String × DataTree α label attr)) :
    (DataTree.node dataset children).lookup [] = some ⟨dataset, []⟩ :=
  rfl

end Silmaril.Formats.Xarray
