module

public import Silmaril.Formats.Sqlite.File.Header.Raw.Defs
import Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.Codec
import Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.Fields

public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

universe u

theorem decode?_iff (b : ByteArray) (h : Raw) :
    decode? b = some h ↔ b = h.encode :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.decode?_iff b h

@[simp] theorem decode?_encode (h : Raw) : decode? h.encode = some h :=
  (decode?_iff _ _).mpr rfl

theorem decode?_isSome (b : ByteArray) : (decode? b).isSome ↔ b.size = 100 := by
  unfold decode?
  split <;> simp_all

theorem toNat_lt (h : Raw) : h.toNat < 256^100 :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.toNat_lt h

theorem ofNat?_iff (n : Nat) (h : Raw) :
    ofNat? n = some h ↔ n = h.toNat :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.ofNat?_iff n h

@[simp] theorem ofNat?_toNat (h : Raw) : ofNat? h.toNat = some h :=
  (ofNat?_iff _ _).mpr rfl

theorem ofNat?_isSome (n : Nat) : (ofNat? n).isSome ↔ n < 256^100 :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.ofNat?_isSome n

theorem read?_iff {V : Type u} [View.Ops V] (v : V) (h : Raw) :
    Raw.read? v = some h ↔ Observed v h :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.read?_iff v h

theorem read?_encode (h : Raw) : Raw.read? (View.ofByteArray h.encode) = some h :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.read?_encode h

theorem project?_of_read? (b : Bytes) (h : Raw) (e : Raw.read? (View.ofBytes b) = some h) :
    h.project? = parseHeader? b :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.project?_of_read? b h e

/-- Every slot agrees with the existing big-endian reader on the same
observation, even when the header would fail admission. -/
theorem Observed.readBE? {V : Type u} [View.Ops V] {v : V} {h : Raw}
    (seen : Observed v h) (f : Field) :
    View.readBE? v f.offset f.width = some (h.value f) :=
  Silmaril.Proofs.Formats.Sqlite.File.Header.Raw.observed_field seen f

end Silmaril.Formats.Sqlite.File.Header.Raw
