module

public import Silmaril.Prelude.Sector.Chunk.Defs

/-! # 4096-byte storage pages: the common interface

A **storage page** is 4096 bytes; a **BLAKE3 chunk** (`Blake3Chunk`) is 1024 bytes, so a page
holds chunks `0 … 3`. `StoragePage P` is the interface every representation provides:

| operation | meaning |
|---|---|
| `toListLE p` | the 4096 bytes in stream order (byte `0` first) |
| `getByte p i`, `setByte p i b` | byte `i : Fin 4096` |
| `chunk p q` | chunk `q : Fin 4`: bytes `[1024 q, 1024 q + 1024)` as a `Blake3Chunk` |
| `zero` | 4096 zero bytes |
| `ofListLE bs` | the page with bytes `bs` when `bs.length = 4096` (other lengths: unspecified) |

`LawfulStoragePage P` states the laws **over the byte view `toListLE`**, not over `=` on `P`: a
representation may have several terms for one byte string (`Silmaril.Machine.Page.Page` keeps a
uniform half as one node or as two), so `p = q` is too strong and `Equiv p q` (same bytes) is
the content equality.

Derived operations, defined once for every representation: `ofList?` (checked length),
`ofChunks` (four chunks), `convert` (between representations, through bytes) and `Equiv`.
Theorems are in `Silmaril.Prelude.Sector.Storage.Thms`.

Lengths, padding, chunk counters and hashing are not part of this interface.
-/

@[expose] public section

namespace Silmaril

/-- Operations of a 4096-byte storage page representation. -/
class StoragePage (P : Type) where
  /-- 4096 zero bytes. -/
  zero : P
  /-- The page with bytes `bs` (stream order), for `bs.length = 4096`. -/
  ofListLE : List UInt8 → P
  /-- The 4096 bytes in stream order. -/
  toListLE : P → List UInt8
  /-- Byte `i`. -/
  getByte : P → Fin 4096 → UInt8
  /-- Replace byte `i`. -/
  setByte : P → Fin 4096 → UInt8 → P
  /-- BLAKE3 chunk `q`: bytes `[1024 q, 1024 q + 1024)`. -/
  chunk : P → Fin 4 → Blake3Chunk

open StoragePage in
/-- The laws of a storage page, over its byte view. -/
class LawfulStoragePage (P : Type) [StoragePage P] : Prop where
  length_toListLE (p : P) : (toListLE p).length = 4096
  getElem?_toListLE (p : P) (i : Fin 4096) : (toListLE p)[i.val]? = some (getByte p i)
  getByte_setByte_self (p : P) (i : Fin 4096) (b : UInt8) : getByte (setByte p i b) i = b
  getByte_setByte_of_ne (p : P) {i j : Fin 4096} (h : i ≠ j) (b : UInt8) :
    getByte (setByte p i b) j = getByte p j
  toListLE_ofListLE (bs : List UInt8) (h : bs.length = 4096) : toListLE (ofListLE bs : P) = bs
  toListLE_zero : toListLE (zero : P) = List.replicate 4096 0
  toListLE_chunk (p : P) (q : Fin 4) :
    (chunk p q).toListLE = ((toListLE p).drop (1024 * q.val)).take 1024

namespace StoragePage

variable {P : Type} [StoragePage P]

/-- **Checked** on the length: the page with bytes `bs`, or `none` unless `bs.length = 4096`. -/
def ofList? (bs : List UInt8) : Option P :=
  if bs.length = 4096 then some (ofListLE bs) else none

/-- The page whose chunk `q` is `c q`. -/
def ofChunks (c : Fin 4 → Blake3Chunk) : P :=
  ofListLE ((c 0).toListLE ++ (c 1).toListLE ++ (c 2).toListLE ++ (c 3).toListLE)

/-- The same bytes in another representation. -/
def convert (Q : Type) [StoragePage Q] (p : P) : Q := ofListLE (toListLE p)

/-- Same bytes: the content equality of storage pages. -/
def Equiv (p q : P) : Prop := toListLE p = toListLE q

end StoragePage

end Silmaril
