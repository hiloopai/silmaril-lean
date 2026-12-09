module

public import Silmaril.Crypto.Blake3.Page.Swar.Defs
public import Silmaril.Crypto.Blake3.Page.Thms
public import Silmaril.Crypto.Blake3.Swar.Thms
public import Silmaril.Crypto.Blake3.O256.Thms
import Silmaril.Proofs.Crypto.Blake3.Page.Swar

/-! # Paged BLAKE3 on packed values: agreement with the specification

All statements are for **every** input. The SWAR compression (`Swar.compressNat`, proved equal to
`compress32` in `Silmaril.Crypto.Blake3.Swar.Thms`) is reached through #6961's packed boundary
theorems `Swar.chunkOutputNat_unpack` and `Swar.parentNat_eq`. Nothing here re-proves
compression.

* `Swar.pageOutputNat_eq_chunkOutputNat`: the two-sector path (blocks `0 … 7` from `first.val`,
  `8 … 15` from `second.val`) is `chunkOutputNat … 1024 page.toNat`. This is pure `Nat`
  arithmetic on the sectors.
* `Swar.pageOutputNat_eq` / `Swar.pageCVSwar_eq`: page → packed CV / ROOT output is the spec
  `chunkOutput compress32` / `chunkCV compress32` of the page's 1024 bytes.
* `PageChunk.outputNat_eq`, `PageChunk.cvSwar_eq`: also for partial pages (logical length).
* `pageTreeRootSwar_eq`, `pageTreeCVSwar_eq`: any tree of page chunks.
* `PagedInput.hashSwar_eq`: the paged SWAR digest is `PagedInput.hash compress32`, with no
  condition. With `Valid` and `first = 0` it is `hashFold compress32` of the message bytes
  (`PagedInput.hashSwar_eq_hashFold`), and so `Swar.hashSwar` of them and the relational `hash?`
  (`PagedInput.hash?_hashSwar`).
-/

set_option exponentiation.threshold 8192

@[expose] public section

namespace Silmaril.Crypto.Blake3

open Silmaril Swar

theorem Swar.pageOutputNat_eq_chunkOutputNat (root : Bool) (chunk : Nat) (page : Blake3Page) :
    pageOutputNat root chunk page = chunkOutputNat root chunk 1024 page.toNat :=
  Proofs.Crypto.Blake3.Page.Swar.pageOutputNat_eq_chunkOutputNat root chunk page

/-- **Page → packed output.** -/
theorem Swar.pageOutputNat_eq (root : Bool) (chunk : Nat) (page : Blake3Page) :
    pageOutputNat root chunk page = (CV.toO256 (chunkOutput compress32 root ⟨chunk, page.toListLE⟩)).toNat :=
  Proofs.Crypto.Blake3.Page.Swar.pageOutputNat_eq root chunk page

/-- **Page → O256 CV.** -/
theorem Swar.pageCVSwar_eq (chunk : Nat) (page : Blake3Page) :
    pageCVSwar chunk page = chunkCV compress32 ⟨chunk, page.toListLE⟩ := by
  rw [pageCVSwar, pageOutputNat_eq, Proofs.Crypto.Blake3.Page.Swar.ofNat_toO256]; rfl

/-- The SWAR page path is the parameterized page path with `compress32`. -/
theorem Swar.pageCVSwar_eq_pageCV (chunk : Nat) (page : Blake3Page) :
    pageCVSwar chunk page = pageCV compress32 chunk page := by
  rw [pageCVSwar_eq, Blake3.pageCV_eq]

theorem PageChunk.outputNat_eq (root : Bool) (c : PageChunk) :
    c.outputNat root = (CV.toO256 (chunkOutput compress32 root c.toChunk)).toNat :=
  Proofs.Crypto.Blake3.Page.Swar.outputNat_eq root c

theorem PageChunk.cvSwar_eq (c : PageChunk) : c.cvSwar = c.cv compress32 :=
  Proofs.Crypto.Blake3.Page.Swar.cvSwar_eq c

theorem pageTreeCVSwar_eq (tree : BinTree PageChunk) : pageTreeCVSwar tree = pageTreeCV compress32 tree :=
  Proofs.Crypto.Blake3.Page.Swar.pageTreeCVSwar_eq tree

theorem pageTreeRootSwar_eq (tree : BinTree PageChunk) :
    pageTreeRootSwar tree = (pageTreeRoot compress32 tree).toO256 :=
  Proofs.Crypto.Blake3.Page.Swar.pageTreeRootSwar_eq tree

namespace PagedInput

/-- The paged SWAR digest is the paged digest with `compress32`, for every paged input. -/
theorem hashSwar_eq (x : PagedInput) : x.hashSwar = x.hash compress32 := by
  rw [hashSwar, pageTreeRootSwar_eq, O256.toCV_toO256]; rfl

/-- **Root hashing.** It is `hashFold compress32` of the message bytes. -/
theorem hashSwar_eq_hashFold {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) :
    x.hashSwar = hashFold compress32 x.bytes := by
  rw [hashSwar_eq, hash_eq_hashFold compress32 valid zero]

/-- It is #6961's `Swar.hashSwar` (the byte-list SWAR hash) of the message bytes. -/
theorem hashSwar_eq_swar {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) :
    x.hashSwar = Swar.hashSwar x.bytes := by
  rw [hashSwar_eq_hashFold valid zero, Swar.hashSwar_eq]

/-- The relational executable `hash?` returns the paged SWAR digest. -/
theorem hash?_hashSwar {x : PagedInput} (valid : x.Valid) (zero : x.first = 0) (small : validSize x.size) :
    hash? (some ∘ compress32) x.bytes = some x.hashSwar := by
  rw [hashSwar_eq]; exact hash?_eq compress32 valid zero small

/-- A paged subtree's SWAR chaining value is its relational (non-root) evaluation. -/
theorem eval_cvSwar {x : PagedInput} (valid : x.Valid) (small : validSize (x.first + x.size)) :
    eval? (some ∘ compress32) false (geometry x.first x.size) (disclose (geometry x.first x.size) x.bytes) =
      some x.cvSwar.toCV := by
  rw [cvSwar, pageTreeCVSwar_eq]; exact eval_cv compress32 valid small

end PagedInput

end Silmaril.Crypto.Blake3
