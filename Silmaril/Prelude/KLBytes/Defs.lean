module

public import Silmaril.Prelude.Bytes.Thms
public import Init.Data.List.Count
import Init.Omega

/-! # Measured binary text

`KLBytes` uses the length cache of a well-formed `KBytes` and caches the
number of LF bytes. Every other byte, including CR and invalid UTF-8, is
ordinary content and is preserved verbatim.

Offsets and lines are zero-based. An offset is a boundary in `[0, byteCount]`
and belongs to the line given by the number of LFs strictly before it. The
boundary immediately before an LF belongs to the line that LF terminates.
Line 0 starts at offset 0 even for empty input. Each LF starts the next line
at the boundary immediately after it, so a trailing LF gives an empty final
line at EOF. Lines range from 0 through `lfCount` inclusive.

Construction and slicing count LFs in the decoded bytes. Offset lookup
measures a prefix, and line-start lookup searches the decoded byte list.
Concatenation reuses the cached counts and the underlying `KBytes` append.
-/

@[expose] public section

namespace Silmaril

/-- Raw bytes with a correct cached length and LF count. -/
structure KLBytes where
  /-- The original byte tree. -/
  toBytes : KBytes
  /-- The length caches of the byte tree are correct. -/
  bytes_wf : toBytes.wf = true
  /-- The cached number of LF (0x0A) bytes. -/
  lfCount : Nat
  /-- The LF cache agrees with the raw bytes. -/
  lfCount_eq : lfCount = toBytes.toList.count 0x0A

namespace KLBytes

/-- The byte tree's cached length. -/
def byteCount (t : KLBytes) : Nat := t.toBytes.len

/-- There is one line plus one more for every LF. -/
def lineCount (t : KLBytes) : Nat := t.lfCount + 1

/-- Measure a well-formed byte tree, retaining the tree itself. -/
def ofBytes (bytes : KBytes) (h : bytes.wf = true) : KLBytes :=
  ⟨bytes, h, bytes.toList.count 0x0A, rfl⟩

/-- Empty text, with zero bytes and one empty line. -/
def empty : KLBytes := ofBytes KBytes.empty rfl

/-- Concatenate two texts in byte order and add their cached measures. -/
def append (a b : KLBytes) : KLBytes where
  toBytes := a.toBytes ++ b.toBytes
  bytes_wf := KBytes.wf_append a.bytes_wf b.bytes_wf
  lfCount := a.lfCount + b.lfCount
  lfCount_eq := by rw [KBytes.toList_append, List.count_append, a.lfCount_eq, b.lfCount_eq]

instance : Append KLBytes := ⟨append⟩

/-- Retain the bytes in the in-range half-open window `[off, off + width)`. -/
def slice (t : KLBytes) (off width : Nat) (h : off + width ≤ t.byteCount) : KLBytes :=
  ofBytes (t.toBytes.slice off width) (KBytes.wf_slice _ _ _ t.bytes_wf h)

/-- Replace the in-range window. A zero width inserts, and an empty replacement deletes. -/
def replace (t : KLBytes) (off width : Nat) (h : off + width ≤ t.byteCount)
    (replacement : KLBytes) : KLBytes :=
  t.slice 0 off (by omega) ++ replacement ++
    t.slice (off + width) (t.byteCount - (off + width)) (by omega)

/-- The line containing the given byte boundary, or `none` past EOF. -/
def lineOfOffset? (t : KLBytes) (off : Nat) : Option Nat :=
  if h : off ≤ t.byteCount then some (t.slice 0 off (by omega)).lfCount else none

/-- The first byte boundary of a line, or `none` if the line is out of range. -/
def lineStart? (t : KLBytes) (line : Nat) : Option Nat :=
  scan t.toBytes.toList line 0
where
  /-- Find the boundary after the indicated number of LFs, starting at offset `off`. -/
  scan : List UInt8 → Nat → Nat → Option Nat
    | _, 0, off => some off
    | [], _ + 1, _ => none
    | b :: bs, line + 1, off =>
      scan bs (if b == 0x0A then line else line + 1) (off + 1)

end KLBytes
end Silmaril
