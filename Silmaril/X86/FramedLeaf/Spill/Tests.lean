module

public import Silmaril.X86.FramedLeaf.Spill.Thms

/-! # The pinned spill rules against the gcc `-O0` inventory

The byte lists are the host reader's slices of `sqlite3Get4byte`,
`sqlite3Put4byte` and `sqlite3_setlk_timeout` in the SQLite 3.54.1 default
x86-64 `-O0` unstripped `libsqlite3.so` (SHA-256 `0b067388…bd4f4`), as
`tools/sqlite-leaf-bundle/check.py` reports them. Each rule accepts exactly its
slice and rejects the others.
-/

@[expose] public section

namespace Silmaril.X86.FramedLeaf.Spill.Tests

def get4Slice : List Byte :=
  [85, 72, 137, 229, 72, 137, 125, 232, 72, 139, 69, 232, 139, 0, 137, 69, 252, 139, 69, 252,
    15, 200, 93, 195]

def put4Slice : List Byte :=
  [85, 72, 137, 229, 72, 137, 125, 232, 137, 117, 228, 139, 69, 228, 15, 200, 137, 69, 252,
    139, 85, 252, 72, 139, 69, 232, 137, 16, 144, 93, 195]

def timeoutSlice : List Byte :=
  [85, 72, 137, 229, 72, 137, 125, 248, 137, 117, 244, 137, 85, 240, 131, 125, 244, 255, 125, 7,
    184, 25, 0, 0, 0, 235, 5, 184, 0, 0, 0, 0, 93, 195]

theorem get4_accepts : check .get4 get4Slice = true := by decide
theorem put4_accepts : check .put4 put4Slice = true := by decide
theorem timeout_accepts : check .setlkTimeout timeoutSlice = true := by decide

example : check .get4 put4Slice = false := by decide
example : check .put4 timeoutSlice = false := by decide
example : check .setlkTimeout get4Slice = false := by decide

/-- The `-O2` get recipe is not the `-O0` body. -/
example : check .get4 BufferLeaf.Rule.get4.bytes = false := by decide

end Silmaril.X86.FramedLeaf.Spill.Tests
