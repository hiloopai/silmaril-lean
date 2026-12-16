module

public import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Overflow
public import Silmaril.Formats.Sqlite.File.Image.Blob.Representation

/-! Optional layout representations for exact storage, with byte alignment.
These are wire layouts and make no claim about C object alignment. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.WireRep

open BTree.Wire
variable {f : Integrity.Ownership.Frame} {i : File.Image} {n r : Nat}
  {k : PageKind} {p : Local.Page f n}

instance : LayoutLike PageView := dynamic _
instance : HasDynamicLayoutRep PageView := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := PageView)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike PayloadView := dynamic _
instance : HasDynamicLayoutRep PayloadView := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := PayloadView)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike Integrity.Overflow.Payload := dynamic _
instance : HasDynamicLayoutRep Integrity.Overflow.Payload := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Integrity.Overflow.Payload)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike (Local.Cell p) := dynamic _
instance : HasDynamicLayoutRep (Local.Cell p) := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := (Local.Cell p))) := ⟨Blob.bytes, fun _ => rfl⟩

instance : HasLayout (Local.Page f n) := fixed _
instance : HasLayoutRep (Local.Page f n) := fixedRep _
instance : HasPackedLayout (Local.Page f n) := packedRep _
instance : IsPacked (Local.Page f n) := ⟨rfl, fun _ _ => Iff.rfl⟩
instance : LayoutRep.Selector (layoutRep (Local.Page f n)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : LayoutRep.Selector (HasPackedLayout.model (T := (Local.Page f n))) := ⟨Blob.bytes, fun _ => rfl⟩

instance : HasLayout (Local.OfKind f n k) := fixed _
instance : HasLayoutRep (Local.OfKind f n k) := fixedRep _
instance : HasPackedLayout (Local.OfKind f n k) := packedRep _
instance : IsPacked (Local.OfKind f n k) := ⟨rfl, fun _ _ => Iff.rfl⟩
instance : LayoutRep.Selector (layoutRep (Local.OfKind f n k)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : LayoutRep.Selector (HasPackedLayout.model (T := (Local.OfKind f n k))) := ⟨Blob.bytes, fun _ => rfl⟩

instance : HasLayout (OverflowPage i n r) := fixed _
instance : HasLayoutRep (OverflowPage i n r) := fixedRep _
instance : HasPackedLayout (OverflowPage i n r) := packedRep _
instance : IsPacked (OverflowPage i n r) := ⟨rfl, fun _ _ => Iff.rfl⟩
instance : LayoutRep.Selector (layoutRep (OverflowPage i n r)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : LayoutRep.Selector (HasPackedLayout.model (T := (OverflowPage i n r))) := ⟨Blob.bytes, fun _ => rfl⟩

end Silmaril.Formats.Sqlite.WireRep
