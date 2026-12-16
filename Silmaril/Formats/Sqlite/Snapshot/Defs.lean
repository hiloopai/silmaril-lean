module

public import Silmaril.Prelude.Blob.Codec.Defs
public import Silmaril.Prelude.Blob.Sized.Thms
public import Silmaril.Prelude.Header.Defs
public import Silmaril.Prelude.Framing.Defs

/-! Exact input bytes and the observation of a selected SQLite reader. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite

variable {α : Type} (reader : ByteArray → Option α)

/-- The reader and its context are part of the type. The witness is erased. -/
structure Snapshot where
  data : ByteArray
  value : α
  accepted : reader data = some value

namespace Snapshot

def read? (data : ByteArray) : Option (Snapshot reader) :=
  let result := reader data
  if h : result.isSome then
    some ⟨data, result.get h, (Option.some_get h).symm⟩
  else none

/-- Read just the bytes visible through the carrier. -/
def readFrom? {S : Type} [Blob.Image S] [Blob.Bytes S] (s : S) :=
  read? reader (Blob.bytes s)

def codec : Blob.Codec (Snapshot reader) := ⟨data⟩

variable {reader}

instance : Blob.Image (Snapshot reader) := Blob.imageOfBytes data
instance : Blob.Bytes (Snapshot reader) := Blob.Bytes.ofFn data
instance : Blob.DynSized (Snapshot reader) := Blob.DynSized.ofBytes

theorem data_injective : Function.Injective (@data α reader) := by
  rintro ⟨b, x, hx⟩ ⟨_, y, hy⟩ rfl
  cases Option.some.inj (hx.symm.trans hy)
  rfl

@[simp] theorem read?_data (s : Snapshot reader) : read? reader s.data = some s := by
  rw [read?, dite_eq_left (by simp [s.accepted])]
  exact congrArg some (data_injective rfl)

instance : Blob.Decoder (codec reader) := ⟨read? reader, read?_data⟩

instance : Header.Faithful (Snapshot reader) :=
  ⟨fun h => data_injective (Blob.ofBytes_inj.mp h)⟩

end Snapshot

/-- All byte strings yielding this observation under the chosen reader.
The set may be empty or contain strings of different lengths. -/
structure Sources (reader : ByteArray → Option α) where
  value : α

namespace Sources

/-- Select locally on the underlying carrier, without changing its intrinsic images. -/
@[instance_reducible] def image : Blob.Image α := ⟨fun x b => reader b.out = some x⟩

def range : ReadRange Blob α := ReadRange.ofPartial (fun b => reader b.out)

/-- Read an observation itself, avoiding a global identity instance on its carrier. -/
abbrev Reads {S : Type} [Blob.Image S] (s : S) (x : α) : Prop :=
  letI := Image.ofFn (id : α → α)
  ReadBoth (range reader) s x

variable {reader}

instance : Blob.Image (Sources reader) := ⟨fun x b => reader b.out = some x.value⟩
instance : Image (Snapshot reader) (Sources reader) := ⟨fun x s => s.value = x.value⟩

end Sources

def Snapshot.sources {reader : ByteArray → Option α} (s : Snapshot reader) : Sources reader :=
  ⟨s.value⟩

end Silmaril.Formats.Sqlite
