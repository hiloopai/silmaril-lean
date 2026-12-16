module

public import Silmaril.Prelude.ValueFamily.CStruct.Reflect
public import Silmaril.Prelude.ValueFamily.CStruct.Providers
import Silmaril.Prelude.CReflect.Thms

/-! # Compare an ordered family with an actual record binding -/

public section
namespace Silmaril.ValueFamily.CStruct

open CReflect (FieldProviders Group Profile Slots)
variable {Fam : Type _} {A ι : Type} (abi : A) (F : Fam) [Family.{_,0,0} F] [Labels F] [Ordered F]
variable {s : Slots} [m : SlotMap F s] {node : LayoutTree.Tree ι}

private theorem cast_aggregate {n k : Nat} (e : n = k) (f : Fin k → Layout) (packed : Bool) :
    e ▸ CLayout.aggregate .struct packed (fun j => f (j.cast e)) =
      CLayout.aggregate .struct packed f := by cases e; rfl

/-- Compare with any selected profile when the actual ordered field geometries agree. -/
theorem placement_eq [l : FieldLayouts abi F] (g : Group .struct s node)
    (same : ∀ t, (l.atTag t).layout = (g.member (SlotMap.index F s t)).layout) :
    m.count_eq ▸ placement abi F g.packed = g.placement := by
  unfold placement
  simp only [same, SlotMap.index, toFin, fromFin, Ordered.to_from, Group.member, s.to_from, CReflect.child_layout]
  exact cast_aggregate m.count_eq (fun j => (g.members j).layout) g.packed

variable (ps : FieldProviders (.explicit abi) ι s)

theorem layout_atTag (t : Tag F) :
    ((FieldLayouts.ofProviders abi F ps).atTag t).layout = (ps (SlotMap.index F s t)).layout := by
  rw [← SlotMap.atProvider_layout F ps t, ← fieldProvider_ofProviders abi F ps t]
  rfl

theorem placement_ofProviders (g : Group .struct s node)
    (ok : ∀ i, (ps i).matches (g.member i)) :
    letI := FieldLayouts.ofProviders abi F ps
    m.count_eq ▸ placement abi F g.packed = g.placement := by
  let _ := FieldLayouts.ofProviders abi F ps
  exact placement_eq abi F g fun t => (layout_atTag abi F ps t).trans (ok _).layout_eq.symm

private theorem cast_field {n k : Nat} (e : n = k) (l : CLayout.Layout n) :
    (e ▸ l : CLayout.Layout k).field = l.field := by cases e; rfl

theorem layout_ofProviders (g : Group .struct s node)
    (ok : ∀ i, (ps i).matches (g.member i)) :
    letI := FieldLayouts.ofProviders abi F ps
    layoutOf (CStruct abi F g.packed) = node.layout := by
  let _ := FieldLayouts.ofProviders abi F ps
  change (placement abi F g.packed).field = _
  rw [← cast_field m.count_eq, placement_ofProviders abi F ps g ok, g.layout_eq]

private theorem cast_offset {n k : Nat} (e : n = k) (l : CLayout.Layout n) (j : Fin n) :
    (e ▸ l : CLayout.Layout k).offset (j.cast e) = l.offset j := by cases e; rfl

theorem offset_ofProviders (g : Group .struct s node)
    (ok : ∀ i, (ps i).matches (g.member i)) (t : Tag F) :
    letI := FieldLayouts.ofProviders abi F ps
    offset abi F t g.packed = g.placement.offset (s.toFin (SlotMap.index F s t)) := by
  let _ := FieldLayouts.ofProviders abi F ps
  unfold offset SlotMap.index
  rw [s.to_from, ← cast_offset m.count_eq, placement_ofProviders abi F ps g ok]

theorem member_ofProviders (g : Group .struct s node)
    (ok : ∀ i, (ps i).matches (g.member i)) (t : Tag F) :
    letI := FieldLayouts.ofProviders abi F ps
    letI := FieldTrees.ofProviders abi F ps
    (fieldProvider abi F t).matches (g.member (SlotMap.index F s t)) := by
  rw [fieldProvider_ofProviders]
  unfold CReflect.Provider.matches
  rw [SlotMap.atProvider_tree]; exact ok _

end Silmaril.ValueFamily.CStruct
