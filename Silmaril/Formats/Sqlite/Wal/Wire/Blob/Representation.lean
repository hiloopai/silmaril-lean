module

public import Silmaril.Formats.Sqlite.Wal.Wire.Blob.Thms
public import Silmaril.Formats.Sqlite.File.Image.Blob.Representation

/-! Optional layout representations for exact storage, with byte alignment.
These are wire layouts and make no claim about C object alignment. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.WireRep

variable {w : Wal.Wire.Raw} {k : Nat}

instance : LayoutLike Wal.Wire.Raw := dynamic _
instance : HasDynamicLayoutRep Wal.Wire.Raw := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Wal.Wire.Raw)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike Wal.Wire.Checked := dynamic _
instance : HasDynamicLayoutRep Wal.Wire.Checked := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Wal.Wire.Checked)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike Wal.Snapshot.Visible := dynamic _
instance : HasDynamicLayoutRep Wal.Snapshot.Visible := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Wal.Snapshot.Visible)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : HasLayout (Wal.Wire.FrameAt w k) := fixed _
instance : HasLayoutRep (Wal.Wire.FrameAt w k) := fixedRep _
instance : HasPackedLayout (Wal.Wire.FrameAt w k) := packedRep _
instance : IsPacked (Wal.Wire.FrameAt w k) := ⟨rfl, fun _ _ => Iff.rfl⟩
instance : LayoutRep.Selector (layoutRep (Wal.Wire.FrameAt w k)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : LayoutRep.Selector (HasPackedLayout.model (T := (Wal.Wire.FrameAt w k))) := ⟨Blob.bytes, fun _ => rfl⟩

end Silmaril.Formats.Sqlite.WireRep
