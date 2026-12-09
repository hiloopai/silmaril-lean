module

import Silmaril.Crypto.Blake3.Page.Include.Elab

/-! # `blake3_pages_def`: fixtures

The fixtures in `tests/crypto/blake3-paged` come from `reference.py` there. Byte `i` is
`(31 i + 7) % 251`, except that `z3000` ends in 200 zero bytes. Every pinned digest and every
`cv_j` literal compared below was computed by `reference.py show`, a BLAKE3 implementation
independent of the Lean code that `selftest` checks against the official vectors. The digests
agree with `b3sum`. `hello` is the pinned `examples/dyn/pinned/hello-gcc` (15,960 bytes: 4 pages,
the last partial, and 16 chunks).

The sizes cover the cases of the design. `p0` has no page and one empty chunk. `p1` and `p1024`
are one root chunk. `p1025` has two chunks in one partial page. `p4096` is one full page whose
four-chunk subtree is the root. `p5000` has two pages, the second partial, and a partial last
chunk. `z3000` ends in trailing zero bytes, which are data, not padding.
-/

namespace Silmaril.Crypto.Blake3.Page.Include.Tests

open Silmaril Silmaril.Crypto.Blake3

blake3_pages_def p0 from_file "../../../../../tests/crypto/blake3-paged/p0.bin"
  blake3 "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
blake3_pages_def p1 from_file "../../../../../tests/crypto/blake3-paged/p1.bin"
  blake3 "448bd8dd9624154a690f8e84dc52d6f633ba7cd545c4d3c9b4e0f6a2f6fa71f4"
blake3_pages_def p1024 from_file "../../../../../tests/crypto/blake3-paged/p1024.bin"
  blake3 "2bb8027c8b01bfed27435a029a97214fb9af369f15850e848bfaaae4dc55906e"
blake3_pages_def p1025 from_file "../../../../../tests/crypto/blake3-paged/p1025.bin"
  blake3 "38625f4b3b99215711f7b2361c9ecb7e8aa22bd5639554075a545cc54ab64685"
blake3_pages_def p4096 from_file "../../../../../tests/crypto/blake3-paged/p4096.bin"
  blake3 "875d98e0b46fdc69dcd1c375119e658424a15a375f2dfb12a5fbccf18192f02c"
blake3_pages_def p5000 from_file "../../../../../tests/crypto/blake3-paged/p5000.bin"
  blake3 "1040a883f6e27eb41a20a0e013719659a5f1c170fd47cdd927c27be8ab1a0bc8"
blake3_pages_def z3000 from_file "../../../../../tests/crypto/blake3-paged/z3000.bin"
  blake3 "4f72d7e51d472773f8f979f87c2bdef037f429e4ee1863b7d8fffc710acca804"
blake3_pages_def hello from_file "../../../../../examples/dyn/pinned/hello-gcc"
  blake3 "272f6093b93059a55d52e6ea17446818cc5bea932c23e005823025aabf7e5897"

/-! ## The end-to-end statements -/

example : hash? (some ∘ compress32) p5000.paged.toBytes = some (digestBytes p5000.root.toCV) :=
  p5000.hash

/-- The same digest through the shared paged hash (`PagedBytes.blake3HashSwar`). -/
example : p5000.paged.blake3HashSwar = digestBytes p5000.root.toCV :=
  PagedBytes.blake3HashSwar_of_cvs _ p5000.cvs_eq p5000.root_eq

/-- The digest, byte by byte as `b3sum` prints it, checked by the kernel. -/
example : digestBytes p5000.root.toCV = [0x10, 0x40, 0xa8, 0x83, 0xf6, 0xe2, 0x7e, 0xb4, 0x1a, 0x20,
    0xa0, 0xe0, 0x13, 0x71, 0x96, 0x59, 0xa5, 0xf1, 0xc1, 0x70, 0xfd, 0x47, 0xcd, 0xd9, 0x27, 0xc2,
    0x7b, 0xe8, 0xab, 0x1a, 0x0b, 0xc8] := by
  decide +kernel

/-! ## Logical length and zero padding -/

example : p5000.paged.size = 5000 := rfl
example : p5000.paged.toBytes.length = 5000 := PagedBytes.length_toBytes _
example : z3000.paged.size = 3000 := rfl

/-- The bytes past the logical length are zero: 3192 bytes of padding after 5000. -/
example : (p5000.paged.padded).drop 5000 = List.replicate 3192 0 := p5000.paged.zero_suffix

/-- The last page of `p5000` holds 904 message bytes in chunk 0 and none in chunks 1–3. -/
example : p5000.page_1.c1 = Blake3Page.zero ∧ p5000.page_1.c3 = Blake3Page.zero := by
  decide +kernel

/-! ## Indices: pages are 4 KiB, chunks are 1 KiB -/

example : p0.paged.pageList = [] := rfl
example : p5000.paged.pageList = [p5000.page_0, p5000.page_1] := rfl
example : hello.paged.pageList.length = 4 := rfl
example : p5000.cvs.length = 5 := rfl
example : p0.cvs.length = 1 := rfl
example : hello.cvs.length = 16 := rfl

/-- Each named chaining value is the specification's chunk CV: chunk 4 of `p5000` is the first 904
bytes of page 1. -/
example : p5000.cv_4 = chunkCV compress32 ⟨4, p5000.page_1.c0.toListLE.take 904⟩ := by
  rw [← p5000.cv_4_eq, PageChunk.cvSwar_eq, PageChunk.cv_eq]; rfl

/-! ## Chaining values against the independent reference -/

example : p5000.cv_0 = 0x22d146239aba4fd1fd9cc1b7aa3d775ff31b93d2f26bb034a48d39806104279a#256 := rfl
example : p5000.cv_1 = 0x030870f607b0138e997dcbc6cea6eb7b2bd3f76df87133d048da4d7b0f550aa1#256 := rfl
example : p5000.cv_2 = 0x14ecba82e9f33acd275f334818f5657fee6f134ff44cf2fb5e443e976d946760#256 := rfl
example : p5000.cv_3 = 0xb935cf7cd3401fd22560c92429c675702995bb3828f8483c522ec9db6c52dbc5#256 := rfl
example : p5000.cv_4 = 0x0b21b9f9858c8d6bb54594cb41f9979def7e72fce785db8f6c3d114e7e36f2fd#256 := rfl
example : p1025.cv_1 = 0x504960d0602fc3be9a6361ce465c8ca17154ee48e945e8b06b876cac8e9a670b#256 := rfl
example : z3000.cv_2 = 0xf2759e0aaa84d1d08cb257b490aa8162ad3f6fbfedc3ce7676897554e53abac9#256 := rfl
example : hello.cv_0 = 0xde6ea4601296d85aed850f1ca62b0dd9a1aa0676560e0e0a42259ff0eeefed7a#256 := rfl
example : hello.cv_15 = 0x2a3d1ac3c1f161a2866144f990efba5b5367488d0794a3bf0a0d2fdac378ed5e#256 := rfl

/-! ## Root and non-root -/

/-- A one-chunk file: the root is the ROOT-flagged chunk output, not its chaining value. -/
example : p1024.root ≠ p1024.cv_0 := by decide +kernel

/-- One full page: its four-chunk subtree is the whole tree, so its value is the ROOT-flagged
parent, not the non-root `parentCVSwar` a larger file would use for the same page. -/
example : p4096.root ≠ Swar.parentCVSwar (Swar.parentCVSwar p4096.cv_0 p4096.cv_1)
    (Swar.parentCVSwar p4096.cv_2 p4096.cv_3) := by
  decide +kernel

/-! ## Errors -/

/-- error: blake3_pages_def: Silmaril.Crypto.Blake3.Page.Include.Tests.p1.len is already declared -/
#guard_msgs in
blake3_pages_def p1 from_file "../../../../../tests/crypto/blake3-paged/p1.bin"
  blake3 "448bd8dd9624154a690f8e84dc52d6f633ba7cd545c4d3c9b4e0f6a2f6fa71f4"

/--
error: blake3_pages_def: "../../../../../tests/crypto/blake3-paged/p1.bin" hashes to 448bd8dd9624154a690f8e84dc52d6f633ba7cd545c4d3c9b4e0f6a2f6fa71f4, not the pinned af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262
-/
#guard_msgs in
blake3_pages_def wrongPin from_file "../../../../../tests/crypto/blake3-paged/p1.bin"
  blake3 "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"

/--
error: blake3_pages_def: cannot read "absent.bin": no such file. There is no fallback: commit the file or fetch it before building.
-/
#guard_msgs in
blake3_pages_def absent from_file "absent.bin"

/-- error: blake3_pages_def: the path must be relative to the current source file, got "/etc/hostname" -/
#guard_msgs in
blake3_pages_def absolute from_file "/etc/hostname"

/--
error: blake3_pages_def: "../../../../../tests/crypto/blake3-paged/p1025.bin" has 1025 bytes, above the cap of 1024 (add `max_bytes 1025` to raise it)
-/
#guard_msgs in
blake3_pages_def capped from_file "../../../../../tests/crypto/blake3-paged/p1025.bin" max_bytes 1024

/--
warning: blake3_pages_def: "../../../../../tests/crypto/blake3-paged/p1.bin" is not pinned; add `blake3 "448bd8dd9624154a690f8e84dc52d6f633ba7cd545c4d3c9b4e0f6a2f6fa71f4"` so that a changed file fails the build
-/
#guard_msgs in
blake3_pages_def unpinned from_file "../../../../../tests/crypto/blake3-paged/p1.bin"

/-! A failed command adds no declaration. -/

/-- error: Unknown identifier `wrongPin.len` -/
#guard_msgs in
#check wrongPin.len

end Silmaril.Crypto.Blake3.Page.Include.Tests
