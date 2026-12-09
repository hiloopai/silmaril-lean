module

public import Silmaril.Machine.Page.Defs
public import Silmaril.Prelude.Sector.Storage.Defs

/-! # `Machine.Page` trees as 4096-byte storage pages

The height-12 compressed byte tree `Silmaril.Machine.Page.Page 12` (`Page4K`) as a
`StoragePage`, without changing `Silmaril.Machine.Page`:

* `toListLE`: `uniform b` at height `h` is `2 ^ h` copies of `b`; a branch is its left half's
  bytes, then its right half's.
* `ofListLE h bs`: split at `2 ^ h` recursively; leaves are single bytes, and `Page.mkBranch`
  collapses equal uniform halves, so a constant list gives one `uniform` node.
* `getByte`/`setByte` are `Page.readFin`/`Page.updateFin`.
* `chunk p q`: descend to the quarter of `p` holding chunk `q` (two `Page.left`/`Page.right`
  steps), list its 1024 bytes and read them as a `Blake3Chunk`.

A byte string has several `Page` terms (`uniform b` vs `branch (uniform b) (uniform b)` built
without `mkBranch`), so the storage laws hold over `toListLE`. The theorems are in
`Silmaril.Machine.PageStorage.Thms`.
-/

@[expose] public section

namespace Silmaril.Machine.PageStorage

open Silmaril.Machine.Page

/-- The bytes of a height-`h` page in stream order (`2 ^ h` of them). -/
def toListLE : {h : Nat} → Page h → List UInt8
  | h, .uniform b => List.replicate (2 ^ h) b
  | _, .branch l r => toListLE l ++ toListLE r

/-- The height-`h` page with bytes `bs`, for `bs.length = 2 ^ h`. -/
def ofListLE : (h : Nat) → List UInt8 → Page h
  | 0, bs => .uniform (bs.headD 0)
  | h + 1, bs => Page.mkBranch (ofListLE h (bs.take (2 ^ h))) (ofListLE h (bs.drop (2 ^ h)))

/-- The quarter (height 10, 1024 bytes) of a 4096-byte page holding chunk `q`. -/
def quarter (p : Page 12) (q : Fin 4) : Page 10 :=
  let half : Page 11 := if q.val < 2 then p.left else p.right
  if q.val % 2 = 0 then half.left else half.right

/-- Chunk `q` of a 4096-byte page. -/
def chunk (p : Page 12) (q : Fin 4) : Blake3Chunk := Blake3Chunk.ofListLE (toListLE (quarter p q))

instance : StoragePage (Page 12) where
  zero := .uniform 0
  ofListLE := ofListLE 12
  toListLE := toListLE
  getByte := Page.readFin
  setByte := Page.updateFin
  chunk := chunk

end Silmaril.Machine.PageStorage
