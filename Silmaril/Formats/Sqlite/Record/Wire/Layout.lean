module

public import Silmaril.Formats.Sqlite.Record.Wire.Thms
public import Silmaril.Formats.Sqlite.Snapshot.Layout

/-! Optional wire geometry of the source record and individual payloads. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Record

instance : LayoutLike Parsed := ⟨fun r => .packed r.source.length⟩
instance : HasDynamicLayoutRep Parsed :=
  ⟨.ofBytes _ Blob.bytes (fun r => r.source.materialize_length)⟩
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Parsed)) :=
  ⟨Blob.bytes, fun _ => rfl⟩

instance : LayoutLike Column := ⟨fun c => .packed c.payload.length⟩
instance : HasDynamicLayoutRep Column :=
  ⟨.ofBytes _ Blob.bytes (fun c => c.payload.materialize_length)⟩
instance : LayoutRep.Selector (HasDynamicLayoutRep.model (T := Column)) :=
  ⟨Blob.bytes, fun _ => rfl⟩

theorem Parsed.model_iff (r : Parsed) (b : ByteArray) :
    HasDynamicLayoutRep.model.valid r b ↔ Blob.IsImage r (Blob.ofBytes b) :=
  Blob.ofBytes_inj.symm

theorem Column.model_iff (c : Column) (b : ByteArray) :
    HasDynamicLayoutRep.model.valid c b ↔ Blob.IsImage c (Blob.ofBytes b) :=
  Blob.ofBytes_inj.symm

/-- Reuse a fixed-width byte carrier when the code is supplied externally. -/
def Wire.PayloadSnapshot.fixed {code : Nat} (s : Wire.PayloadSnapshot code) :
    Blob.FixedBytes (serialType code).width := ⟨s.data, s.size_eq⟩

theorem Wire.PayloadSnapshot.fixed_valEq {code : Nat} (s : Wire.PayloadSnapshot code) :
    Blob.ValEq s.fixed s := (Blob.valEq_iff_bytes_eq _ _).2 rfl

end Silmaril.Formats.Sqlite.Record
