module

public import Silmaril.Crypto.Blake3.Page.ChunkPage.Defs
public import Silmaril.Crypto.Blake3.Page.Paged.Thms
public import Silmaril.Prelude.Sector.Storage.Thms

/-! # 4 KiB `ChunkPage`s as BLAKE3 paged input: theorems

The `ByteView`/`ChunkView` bridge of `Silmaril.Crypto.Blake3.Page.ChunkPage.Defs` agrees with the
storage interface (`bytes_eq`, `chunkAt_eq`), so the generic paged-hash theorems specialize to
4 KiB pages (`blake3HashSwar_ofBytes`). Pages of other storage representations, including the
non-canonical `Machine.Page.Page 12`, enter through `StoragePage.convert ChunkPage`, which sees only
their bytes (`convert_eq_of_equiv`, `bytes_convert`); no injectivity of those representations is
assumed.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.ChunkPage

open Silmaril.Crypto.Blake3

/-- The `ByteView` bytes are the storage byte view. -/
theorem bytes_eq (p : ChunkPage) : ByteView.bytes p = p.toListLE := rfl

/-- The `ChunkView` chunks are the storage chunks. -/
theorem chunkAt_eq (p : ChunkPage) (q : Fin 4) : p.chunkAt q.val = p.chunk q := by
  unfold chunkAt; congr 1; exact Fin.ext (Nat.mod_eq_of_lt q.isLt)

/-- The chunks hashed for a paged `ChunkPage` string: each page's four chunks, in order. -/
theorem blake3Chunks_eq (x : PagedBytes ChunkPage) :
    x.blake3Chunks = x.pageList.flatMap fun p => [p.c0, p.c1, p.c2, p.c3] := by
  simp [PagedBytes.blake3Chunks, ChunkView.count, ChunkView.chunk, chunkAt, chunk, List.range_succ]

/-- Every byte list, split into 4 KiB pages of four chunks, hashes to its BLAKE3 digest. -/
theorem blake3HashSwar_ofBytes (bs : List UInt8) :
    (PagedBytes.ofBytes bs : PagedBytes ChunkPage).blake3HashSwar = hashFold compress32 bs :=
  PagedBytes.blake3HashSwar_ofBytes bs

/-- A page of any storage representation becomes a `ChunkPage` through its bytes alone. -/
theorem convert_eq_of_equiv {P : Type} [StoragePage P] {p q : P} (h : StoragePage.Equiv p q) :
    StoragePage.convert ChunkPage p = StoragePage.convert ChunkPage q :=
  congrArg ofListLE h

theorem bytes_convert {P : Type} [StoragePage P] [LawfulStoragePage P] (p : P) :
    ByteView.bytes (StoragePage.convert ChunkPage p) = StoragePage.toListLE p :=
  StoragePage.toListLE_convert (Q := ChunkPage) p

end Silmaril.ChunkPage
