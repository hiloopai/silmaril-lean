module

public import Silmaril.Formats.Sqlite.File.Image.Blob.Thms
public import Silmaril.Prelude.LayoutRep.Blob

/-! Optional layout representations for exact storage, with byte alignment.
These are wire layouts and make no claim about C object alignment. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.WireRep

variable (T : Type) [Blob.Image T] [Blob.Bytes T]

/-- All stored bytes matter, including gaps in a physical page. -/
@[instance_reducible] def dynamic [Blob.DynSized T] : LayoutLike T :=
  ⟨fun x => .packed (Blob.byteLength x)⟩

@[instance_reducible] def dynamicRep [Blob.DynSized T] : @HasDynamicLayoutRep T (dynamic T) :=
  letI := dynamic T
  ⟨.ofBytes _ Blob.bytes Blob.bytes_size⟩

@[instance_reducible] def fixed [Blob.Sized T] : HasLayout T := ⟨.packed (Blob.width T)⟩

@[instance_reducible] def fixedRep [Blob.Sized T] : @HasLayoutRep T (fixed T) :=
  letI := fixed T
  ⟨.ofBytes _ Blob.bytes Blob.bytes_size⟩

@[instance_reducible] def packedRep [Blob.Sized T] : HasPackedLayout T :=
  letI := fixed T
  letI := fixedRep T
  .ofDefault (LayoutRep.Model.ofBytes_noPadding _ _ Blob.bytes_size)

theorem dynamic_agrees [Blob.DynSized T] (x : T) (b : ByteArray) :
    (dynamicRep T).model.valid x b ↔ Blob.IsImage x (Blob.ofBytes b) :=
  ((Blob.Bytes.spec x).iff_eq _ |>.trans Blob.ofBytes_inj).symm

theorem fixed_agrees [Blob.Sized T] (x : T) (b : ByteArray) :
    (fixedRep T).model.valid x b ↔ Blob.IsImage x (Blob.ofBytes b) :=
  ((Blob.Bytes.spec x).iff_eq _ |>.trans Blob.ofBytes_inj).symm

variable {n : Nat} {α : Type} {read : ByteArray → Option α}

instance : LayoutLike File.View := dynamic _
instance : HasDynamicLayoutRep File.View := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := File.View)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike File.Image := dynamic _
instance : HasDynamicLayoutRep File.Image := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := File.Image)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike File.Image.Checked := dynamic _
instance : HasDynamicLayoutRep File.Image.Checked := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := File.Image.Checked)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike File.DatabaseFile := dynamic _
instance : HasDynamicLayoutRep File.DatabaseFile := dynamicRep _
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := File.DatabaseFile)) := ⟨Blob.bytes, fun _ => rfl⟩

instance : HasLayout (WireBytes n read) := fixed _
instance : HasLayoutRep (WireBytes n read) := fixedRep _
instance : HasPackedLayout (WireBytes n read) := packedRep _
instance : IsPacked (WireBytes n read) := ⟨rfl, fun _ _ => Iff.rfl⟩
instance : LayoutRep.Selector (layoutRep (WireBytes n read)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : LayoutRep.Selector (HasPackedLayout.model (T := (WireBytes n read))) := ⟨Blob.bytes, fun _ => rfl⟩

end Silmaril.Formats.Sqlite.WireRep
