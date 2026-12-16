module

public import Silmaril.Dwarf.Wire.Writer.Defs
public import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Wire.Writer

/-! # Exact admission conditions and prefix roundtrips -/

public section
namespace Silmaril.Dwarf.Wire.Writer

theorem uint_ok (e : Endian) (n v : Nat) :
    (uint e n v).isOk ↔ v < 256 ^ n := by
  unfold uint
  split <;> simp_all [Except.isOk, Except.toBool]

theorem address_ok (e : Endian) (n v : Nat) :
    (address e n v).isOk ↔ n ∈ [1, 2, 4, 8] ∧ v < 256 ^ n := by
  unfold address
  split <;> simp_all [uint_ok] <;> decide

theorem offset_ok (e : Endian) (f : Format) (s : Section) (o : Offset) :
    (offset e f s o).isOk ↔ o.sectionId = s ∧ o.value < 256 ^ f.offsetSize := by
  unfold offset
  split <;> simp_all [uint_ok] <;> decide

theorem uleb_ok (v : Nat) : (uleb v).isOk ↔ v < 2 ^ 64 := by
  unfold uleb
  split <;> simp_all [Except.isOk, Except.toBool]

theorem sleb_ok (v : Int) : (sleb v).isOk ↔ -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 := by
  unfold sleb
  split <;> simp_all [Except.isOk, Except.toBool]

theorem zbytes_ok (v : List UInt8) : (zbytes v).isOk ↔ 0 ∉ v := by
  unfold zbytes
  split <;> simp_all [Except.isOk, Except.toBool]

theorem length_ok (e : Endian) (f : Format) (n : Nat) :
    (initialLength e f n).isOk ↔ n < f.lengthBound := by
  unfold initialLength
  split <;> simp_all [Except.isOk, Except.toBool]

theorem contribution_ok (e : Endian) (f : Format) (v : List UInt8) :
    (contribution e f v).isOk ↔ v.length < f.lengthBound := by
  unfold contribution initialLength
  split <;> simp_all [Except.map, Except.isOk, Except.toBool]

theorem uint_back (e : Endian) (n v : Nat) (bs : List UInt8)
    (h : uint e n v = .ok bs) : ReadsBack (Wire.uint e n) v bs :=
  Silmaril.Proofs.Dwarf.Wire.Writer.uint_back e n v bs h

theorem address_back (e : Endian) (n v : Nat) (bs : List UInt8)
    (h : address e n v = .ok bs) : ReadsBack (Wire.address e n) v bs :=
  Silmaril.Proofs.Dwarf.Wire.Writer.address_back e n v bs h

theorem offset_back (e : Endian) (f : Format) (s : Section) (o : Offset) (bs : List UInt8)
    (h : offset e f s o = .ok bs) : ReadsBack (Wire.offset e f s) o bs :=
  Silmaril.Proofs.Dwarf.Wire.Writer.offset_back e f s o bs h

theorem uleb_back (v : Nat) (bs : List UInt8) (h : uleb v = .ok bs) :
    ReadsBack Wire.uleb v bs :=
  Silmaril.Proofs.Dwarf.Wire.Writer.uleb_back v bs h

theorem sleb_back (v : Int) (bs : List UInt8) (h : sleb v = .ok bs) :
    ReadsBack Wire.sleb v bs :=
  Silmaril.Proofs.Dwarf.Wire.Writer.sleb_back v bs h

theorem zbytes_back (v bs : List UInt8) (h : zbytes v = .ok bs) :
    ReadsBack Wire.zbytes v bs :=
  Silmaril.Proofs.Dwarf.Wire.Writer.zbytes_back v bs h

theorem length_back (e : Endian) (f : Format) (n : Nat) (bs : List UInt8)
    (h : initialLength e f n = .ok bs) : ReadsBack (Wire.initialLength e) (f, n) bs :=
  Silmaril.Proofs.Dwarf.Wire.Writer.length_back e f n bs h

theorem contribution_back (e : Endian) (f : Format) (v bs tail : List UInt8) (c : Cursor)
    (h : contribution e f v = .ok bs) (hc : c.bytes = bs ++ tail) :
    ∃ body rest, Wire.contribution e c = .ok ((f, body), rest) ∧ body.bytes = v ∧
      Advanced c rest bs.length ∧ rest.bytes = tail :=
  Silmaril.Proofs.Dwarf.Wire.Writer.contribution_back e f v bs tail c h hc

end Silmaril.Dwarf.Wire.Writer
end
