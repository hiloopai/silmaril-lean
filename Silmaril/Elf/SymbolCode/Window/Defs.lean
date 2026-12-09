module

public import Silmaril.Prelude.Bytes.Defs

/-! # Byte windows of kernel bytes (Init + `Silmaril.Prelude.Bytes` only)

`Win t lo hi bs`: the half-open window `[lo, hi)` of `t` holds the bytes `bs`. The statement is
**semantic** (`toList` equality), never a tree-shape equation such as `t.slice lo w = leaf …`:
a window that crosses subtrees keeps node shape. A producer proves windows of its root; a
consumer joins adjacent windows (`Thms.win_adjacent`) without evaluating the root.
-/

@[expose] public section

namespace Silmaril.Elf.SymbolCode

/-- **The half-open window `[lo, hi)` of `t` holds `bs`.** -/
def Win (t : KBytes) (lo hi : Nat) (bs : List UInt8) : Prop :=
  t.wf = true ∧ lo ≤ hi ∧ hi ≤ t.len ∧ (t.toList.drop lo).take (hi - lo) = bs

end Silmaril.Elf.SymbolCode
