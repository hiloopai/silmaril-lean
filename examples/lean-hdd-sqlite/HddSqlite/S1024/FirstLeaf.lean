module

public import HddSqlite.Reader
public import Generated.LeanHdd.SqliteS1024.Leaf_00000000

@[expose] public section

namespace HddSqlite.S1024.FirstLeaf

/-- Read a window of leaf 0 using absolute file offsets. -/
def read : Nat → Nat → Option Nat := leafSlice Generated.LeanHdd.SqliteS1024.Leaf_00000000.tree 0

/-- The ELF magic is readable using the first leaf alone. -/
theorem magic : read 0 4 = some 0x464c457f := by decide +kernel

end HddSqlite.S1024.FirstLeaf
