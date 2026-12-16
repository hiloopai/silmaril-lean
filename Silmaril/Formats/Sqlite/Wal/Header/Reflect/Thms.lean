module

public import Silmaril.Formats.Sqlite.Wal.Header.Reflect.Defs
public import Silmaril.Prelude.CReflect.Projection

public section
namespace Silmaril.Formats.Sqlite.Wal.Header

open ScalarABI (Target)

theorem check?_iff (h : Header) : h.check?.isSome ↔ h.pageSize < UInt32.size := by
  unfold check?; split <;> simp_all

theorem check?_raw {src : Header} {v : Checked} (h : src.check? = some v) :
    v.raw = src := by
  unfold check? at h
  split at h <;> cases h
  rfl

theorem Checked.pageSize_eq (h : Checked) : (h.getField .pageSize).toNat = h.raw.pageSize := rfl

theorem Checked.geometry (abi : Target) :
    (layoutIn abi Checked).toPair = (headerSize, 1) := by cases abi <;> rfl

theorem Word.projection (abi : Target) (w : Word) :
    let p := (CReflect.bindingIn abi Checked).field (0 : Fin 1) w
    (p.offset, p.node.layout.size, p.effective.align) = (4 * w.position.val, 4, 1) := by
  cases abi <;> cases w <;> rfl

/-- The checksum input order bit never changes the order of stored words.
The existing total reader requires a separate length check for file use. -/
theorem Checked.read_eq (h : Checked) (b : ByteArray) (e : h.raw = read b) (w : Word) :
    h.getField w = be32 b (4 * w.position.val) := by
  cases h; cases e; cases w <;> rfl

end Silmaril.Formats.Sqlite.Wal.Header
