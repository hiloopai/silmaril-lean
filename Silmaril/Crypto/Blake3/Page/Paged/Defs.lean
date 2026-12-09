module

public import Silmaril.Crypto.Blake3.Page.Swar.Defs
public import Silmaril.Prelude.Paged.Defs
public import Silmaril.Prelude.Sector.Page.Thms

/-! # BLAKE3 over paged bytes

This module connects the generic storage representation `PagedBytes P` (`Silmaril.Prelude.Paged`)
to BLAKE3.

* `ChunkView P width`: a page of `width = 1024 * count` bytes is `count` BLAKE3 chunks
  (`Blake3Page`s) in stream order. For `Blake3Page` itself, `count = 1`. A 4 KiB storage page has
  `count = 4`, and its instance belongs with that page type.
* `PagedBytes.blake3Input`: the chunks of all pages, cut to the `⌈size / 1024⌉` chunks that hold
  message bytes, with the logical size kept. Padding after `size` never becomes a message byte, and
  a padding-only chunk at the end of a storage page is dropped.
* `PagedBytes.blake3HashSwar` / `PagedBytes.blake3Hash compress`: the BLAKE3 digest of the message, through
  `PagedInput.hashSwar` (SWAR compression) or a compression parameter.

`Silmaril.Crypto.Blake3.Page.Paged.Thms` proves `x.blake3HashSwar = hashFold compress32 x.toBytes`
for every `x`, and so `(ofBytes bs).blake3HashSwar = hashFold compress32 bs` for every byte list.
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril

/-- `Blake3Page` as 1024 bytes in stream order. -/
instance Blake3Page.byteView : ByteView Blake3Page 1024 where
  bytes := Blake3Page.toListLE
  ofBytes bs := Blake3Page.ofNatWrap (KBytes.leVal bs)
  width_pos := by decide
  length_bytes := Blake3Page.length_toListLE
  bytes_ofBytes bs h := (Blake3Page.ofList?_eq_some_iff bs _).mp (by simp [Blake3Page.ofList?, h])
  ofBytes_bytes p := by rw [← Blake3Page.toNat_eq_leVal, Blake3Page.ofNatWrap_toNat]

namespace Crypto.Blake3

/-- Pages of `width = 1024 * count` bytes, each `count` BLAKE3 chunks in stream order. -/
class ChunkView (P : Type) (width : outParam Nat) [ByteView P width] where
  count : Nat
  /-- Chunk `j < count` of a page. -/
  chunk : P → Nat → Blake3Page
  width_eq : width = 1024 * count
  bytes_eq : ∀ p, ByteView.bytes p = ((List.range count).map fun j => (chunk p j).toListLE).flatten

instance : ChunkView Blake3Page 1024 where
  count := 1
  chunk p _ := p
  width_eq := rfl
  bytes_eq p := by simp [ByteView.bytes]

end Crypto.Blake3

namespace PagedBytes

open Crypto.Blake3

variable {P : Type} {width : Nat} [ByteView P width] [ChunkView P width]

/-- The BLAKE3 chunks of all pages, in stream order. -/
def blake3Chunks (x : PagedBytes P) : List Blake3Page :=
  x.pageList.flatMap fun p => (List.range (ChunkView.count P)).map (ChunkView.chunk p)

/-- The paged BLAKE3 input: the chunks that hold message bytes, and the logical size. -/
def blake3Input (x : PagedBytes P) : PagedInput := ⟨0, x.blake3Chunks.take (pageCount 1024 x.size), x.size⟩

/-- The BLAKE3 digest of the message, with the SWAR compression. -/
def blake3HashSwar (x : PagedBytes P) : Crypto.Blake3.Bytes := x.blake3Input.hashSwar

/-- The BLAKE3 digest of the message, with any compression function. -/
def blake3Hash (compress : Crypto.Blake3.Input → Crypto.Blake3.CV) (x : PagedBytes P) : Crypto.Blake3.Bytes :=
  x.blake3Input.hash compress

end PagedBytes

end Silmaril
