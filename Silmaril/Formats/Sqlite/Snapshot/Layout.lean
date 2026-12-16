module

public import Silmaril.Formats.Sqlite.Snapshot.Thms
public import Silmaril.Prelude.LayoutRep.Blob

/-! Optional packed wire geometry. This describes selected bytes, not a native ABI. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Snapshot

variable {α : Type} {reader : ByteArray → Option α}

instance : LayoutLike (Snapshot reader) := ⟨fun s => .packed s.data.size⟩
instance : HasDynamicLayoutRep (Snapshot reader) := ⟨.ofBytes _ data (fun _ => rfl)⟩
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Snapshot reader)) :=
  ⟨data, fun _ => rfl⟩

theorem model_iff (s : Snapshot reader) (b : ByteArray) :
    HasDynamicLayoutRep.model.valid s b ↔ Blob.IsImage s (Blob.ofBytes b) :=
  Blob.ofBytes_inj.symm

theorem noPadding : (HasDynamicLayoutRep.model (T := Snapshot reader)).NoPadding :=
  LayoutRep.Model.ofBytes_noPadding _ _ _

end Silmaril.Formats.Sqlite.Snapshot
