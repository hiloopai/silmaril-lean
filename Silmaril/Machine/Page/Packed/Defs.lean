module

public import Silmaril.Machine.Page.Defs
public import Silmaril.Prelude.PackedNat.Log.Defs

/-! # Compressed pages as packed numbers

`Page h` (`2 ^ h` bytes as a tree with `uniform` nodes) and `PackedLog h`
(`PackedNat (8 * 2 ^ h)`, `Silmaril.Prelude.PackedNat.Log`) hold the same bytes, in the same
order: a `branch l r` keeps bytes `0 … 2 ^ h - 1` in `l`, and `PackedLog.join l r` keeps them in
the low half.

* `Page.toPacked` replaces each `uniform b` by `PackedLog.uniform h b` and each `branch` by
  `PackedLog.join`.
* `Page.ofPacked h` splits the number down to single bytes and rebuilds the tree with
  `Page.mkBranch`, so equal uniform halves collapse.

A `Page` may have several trees for one byte string (`branch (uniform b) (uniform b)` and
`uniform b`), so the laws in `Silmaril.Machine.Page.Packed.Thms` compare pages by their bytes
(`Page.read`), never by `=` on trees. On the packed side `=` is byte equality
(`Page.toPacked_eq_toPacked_iff`).

Named heights: `Page512`, `Page1K`, `Page2K` and `Page4K` convert to `Packed4096`, `Packed8192`,
`Packed16384` and `Packed32768` (the types are equal by `rfl`).
At those heights `compose`, `left` and `right` are the named `ofHalves`, `lowHalf` and
`highHalf`, with the left subtree as the low half (`Page4K.toPacked_compose` and its siblings).
-/

-- `Page` is both the namespace and the type, as in `Silmaril.Machine.Page.Defs`; dot notation
-- (`p.toPacked`) needs the full name `Silmaril.Machine.Page.Page.toPacked`.
set_option linter.dupNamespace false

@[expose] public section

namespace Silmaril.Machine.Page

/-- The page's bytes as one packed number (byte `i` is `read i`). -/
def Page.toPacked : {h : Nat} → Page h → PackedLog h
  | h, .uniform b => PackedLog.uniform h b
  | _, .branch l r => PackedLog.join l.toPacked r.toPacked

/-- The page of a packed number, normalised by `mkBranch`. -/
def Page.ofPacked : (h : Nat) → PackedLog h → Page h
  | 0, x => .uniform (x.getByte 0)
  | h + 1, x =>
    Page.mkBranch (Page.ofPacked h (PackedLog.low x)) (Page.ofPacked h (PackedLog.high x))

end Silmaril.Machine.Page
