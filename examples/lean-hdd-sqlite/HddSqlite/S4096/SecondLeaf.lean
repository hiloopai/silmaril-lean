module

public import HddSqlite.Reader
public import Generated.LeanHdd.SqliteS4096.Leaf_00000001

@[expose] public section

namespace HddSqlite.S4096.SecondLeaf

/-- Read a window of leaf 1 using absolute file offsets. -/
def read : Nat → Nat → Option Nat := leafSlice Generated.LeanHdd.SqliteS4096.Leaf_00000001.tree 32768

/-- The gap between the first two loadable file spans is zero-filled. -/
theorem alignment_gap : read 60440 1000 = some 0 := by decide +kernel

end HddSqlite.S4096.SecondLeaf
