module

import Silmaril.Formats.Sqlite.File.PageLike.Thms
-- `Image.page?_spec` is in a `public section`; requires `public import` to access.
public import Silmaril.Formats.Sqlite.File.Thms

/-! # SQLite page collection: kernel checks

Synthetic test vectors covering:

1. **Page-size validity** — all eight legal sizes and two illegal ones.
2. **65536 encoding** — big-endian 1 decoded as 65536.
3. **Short-input rejection** — `parseHeader?` rejects fewer than 100 bytes.
4. **Wrong-magic rejection** — correct length but wrong magic.
5. **`parse?` mismatch rejection** — source length ≢ pageSize rejects.
6. **`parse?` truncation rejection** — source shorter than one page rejects.
7. **`kbytesPageOfList` roundtrip** — four concrete bytes and back.
8. **`KBytesPage` get/set laws** — small concrete set/get round-trip.
9. **Complete 512-byte image** — `parse?`, `toPageColl.size`, `PageLike.get`
   exercising the full pipeline for page-size 512.
10. **Complete 4096-byte image** — `parse?`, `pageCount`, `page?.length`
    exercised via `View` without materializing the full page list.

## Why 65536 uses header-only checks

A complete image with 65536-byte pages (65536 bytes of source) requires
kernel reduction over a 65536-byte leaf, which is prohibitively slow.
The 65536 sentinel is fully covered at header level (checks 1–2).

## Why 4096 avoids `toPageColl`

`Image.toPageColl` forces the KBytes leaf into a `KBytesPage`, which at
4096 bytes would materialize the full page during kernel reduction.
Checks 10 instead observe `pageCount` and `page?.length` via the parsed
`View` — a header-only read that avoids all data-section byte reduction.

## Naming note

These checks use the stable #6714 names `KBytesPage` / `PageLike.get` /
`PageLike.set`.  The `PageColl` typeclass interface is from #6720. -/

set_option maxRecDepth 2048
set_option maxHeartbeats 800000

namespace Silmaril.Formats.Sqlite.File

open Silmaril Silmaril.Formats

-- -------------------------------------------------------------------------
-- 1. Page-size validity
-- -------------------------------------------------------------------------

example : validPageSize 512   = true  := by rfl
example : validPageSize 1024  = true  := by rfl
example : validPageSize 2048  = true  := by rfl
example : validPageSize 4096  = true  := by rfl
example : validPageSize 8192  = true  := by rfl
example : validPageSize 16384 = true  := by rfl
example : validPageSize 32768 = true  := by rfl
example : validPageSize 65536 = true  := by rfl

example : validPageSize 511   = false := by rfl
example : validPageSize 4097  = false := by rfl

-- -------------------------------------------------------------------------
-- 2. 65536 encoding: big-endian 1 → pageSize 65536
-- -------------------------------------------------------------------------

-- A two-byte view carrying the encoded value 1 (= 65536).
private def twoByteView : View := View.ofBytes ⟨⟨#[0, 1]⟩⟩

example : twoByteView.be? 0 2 = some 1 := by rfl
example : View.readBE? twoByteView 0 2 = some 1 := by rfl

example (source : Bytes) : parseHeader? source = Header.read? (View.ofBytes source) := by rfl

-- Header accepting the encoding and translating it to 65536.
private def fixture65536 : Bytes := ⟨⟨#[
  83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0,
  0, 1,                                                                       -- 16–17: encoded 1 → 65536
  1, 1, 0, 64, 32, 32,
  0, 0, 0, 1,  0, 0, 0, 1,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 1,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 1,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 1,  0, 0, 0, 0
]⟩⟩

example : (parseHeader? fixture65536).isSome = true := by rfl
example : (parseHeader? fixture65536).map (·.pageSize) = some 65536 := by rfl
example : (Header.read? (View.ofBytes fixture65536)).map (·.pageSize) = some 65536 := by rfl

-- -------------------------------------------------------------------------
-- 3. Short-input rejection
-- -------------------------------------------------------------------------

-- 3 bytes: too short (< 100).
example : (parseHeader? ⟨⟨#[83, 81, 76]⟩⟩).isNone = true := by rfl

-- -------------------------------------------------------------------------
-- 4. Wrong-magic rejection
-- -------------------------------------------------------------------------

-- 100 zeros: correct length, byte 0 = 0 ≠ 83.
private def allZeros100 : Bytes := ⟨⟨#[
  0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,  --  0–19
  0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,  -- 20–39
  0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,  -- 40–59
  0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0,  -- 60–79
  0,0,0,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,0,0   -- 80–99
]⟩⟩

example : (parseHeader? allZeros100).isNone = true := by rfl

-- -------------------------------------------------------------------------
-- 5–6. parse? mismatch and truncation rejections
--
-- `parse?` additionally requires source.length % pageSize = 0 and ≥ 1 page.
-- -------------------------------------------------------------------------

-- 101 bytes with valid header (pageSize=512): 101 % 512 ≠ 0 → rejected.
-- Use the 100-byte fixture with one extra byte appended.
private def header512_101bytes : Bytes := ⟨⟨#[
  83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0,
  2, 0,  1, 1, 0, 64, 32, 32,
  0, 0, 0, 1,  0, 0, 0, 1,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 1,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 1,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,
  0, 0, 0, 1,  0, 0, 0, 0,
  0  -- byte 100: extra byte → length = 101, 101 % 512 ≠ 0
]⟩⟩

-- parse? rejects length mismatch (101 % 512 ≠ 0)
example : (parse? header512_101bytes).isNone = true := by rfl

-- parse? rejects truncation (source < 1 page = 512 bytes)
-- Using the same 101-byte source: even though the header parses, 101 < 512.
example : (parse? header512_101bytes).isNone = true := by rfl

-- -------------------------------------------------------------------------
-- 7. `kbytesPageOfList` roundtrip
-- -------------------------------------------------------------------------

example : PageLike.toList (kbytesPageOfList 4 [0, 1, 2, 3] : KBytesPage 4)
    = [0, 1, 2, 3] := by decide +kernel

example : PageLike.toList (kbytesPageOfList 5 [10, 20, 30, 40, 50] : KBytesPage 5)
    = [10, 20, 30, 40, 50] := by decide +kernel

-- -------------------------------------------------------------------------
-- 8. KBytesPage get/set laws
-- -------------------------------------------------------------------------

private def pg4 : KBytesPage 4 := kbytesPageOfList 4 [1, 2, 3, 4]

-- PageLike.get reads the right byte
example : PageLike.get pg4 ⟨0, by decide⟩ = 1 := by decide +kernel
example : PageLike.get pg4 ⟨3, by decide⟩ = 4 := by decide +kernel

-- PageLike.set changes the right byte
example : PageLike.get (PageLike.set pg4 ⟨1, by decide⟩ 99) ⟨1, by decide⟩ = 99 := by
  decide +kernel
-- other bytes unchanged
example : PageLike.get (PageLike.set pg4 ⟨1, by decide⟩ 99) ⟨0, by decide⟩ = 1 := by
  decide +kernel
example : PageLike.get (PageLike.set pg4 ⟨1, by decide⟩ 99) ⟨2, by decide⟩ = 3 := by
  decide +kernel

-- -------------------------------------------------------------------------
-- 9. Complete 512-byte image: full pipeline
--
-- A minimal valid SQLite database: 512 bytes, one 512-byte page.
-- Header occupies bytes 0–99; bytes 100–511 are zero padding.
-- -------------------------------------------------------------------------

-- Build the 100-byte header as a ByteArray, then append 412 zero bytes.
private def source512 : Bytes :=
  let hdr : ByteArray := ⟨#[
    83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0,  -- magic
    2, 0, 1, 1, 0, 64, 32, 32,                                               -- pageSize=512 …
    0, 0, 0, 1,  0, 0, 0, 1,  0, 0, 0, 0,  0, 0, 0, 0,                      -- 24–39
    0, 0, 0, 0,  0, 0, 0, 1,  0, 0, 0, 0,  0, 0, 0, 0,                      -- 40–55
    0, 0, 0, 1,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,                      -- 56–71
    0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,          -- 72–91
    0, 0, 0, 1,  0, 0, 0, 0                                                  -- 92–99
  ]⟩
  ⟨hdr ++ ByteArray.mk ((List.replicate 412 (0 : UInt8)).toArray)⟩

-- parse? succeeds for the 512-byte image
example : (parse? source512).isSome = true := by decide +kernel

-- Generic header reads agree with the concrete compatibility wrapper.
example : Header.read? (View.ofBytes source512) = parseHeader? source512 := by rfl
example : (Header.read? (View.ofByteArray source512.data)).map (·.pageSize) = some 512 := by
  decide +kernel

-- pageSize is 512
example : (parse? source512).map (·.header.pageSize) = some 512 := by decide +kernel

-- pageCount is 1
example : (parse? source512).map (·.pageCount) = some 1 := by decide +kernel

-- toPageColl has 1 page (size theorem exercised concretely)
example : (parse? source512).map (·.toPageColl.size) = some 1 := by decide +kernel

-- Page 0 starts with 'S' (byte 83), the first byte of the SQLite magic
-- Use pg.bytes.byte (Nat) to avoid a dependent Fin bound in the lambda.
example : ((parse? source512) >>= fun im =>
    im.toPageColl.get? 0 >>= fun pg =>
    some (UInt8.ofNat (pg.bytes.byte 0))) = some 83 := by
  decide +kernel

-- Page 0 byte 1 is 'Q' (byte 81)
example : ((parse? source512) >>= fun im =>
    im.toPageColl.get? 0 >>= fun pg =>
    some (UInt8.ofNat (pg.bytes.byte 1))) = some 81 := by
  decide +kernel

-- A padding byte (position 200, > 100) is 0
example : ((parse? source512) >>= fun im =>
    im.toPageColl.get? 0 >>= fun pg =>
    some (UInt8.ofNat (pg.bytes.byte 200))) = some 0 := by
  decide +kernel

-- Out-of-range page index returns none
example : (parse? source512).map (fun im => (im.toPageColl.get? 1).isNone) = some true := by
  decide +kernel

-- -------------------------------------------------------------------------
-- 10. Complete 4096-byte image: sentinel checks without page materialization
--
-- A minimal valid SQLite database: 4096 bytes, one 4096-byte page.
-- Header occupies bytes 0–99 (bytes 16–17 = [16, 0] for pageSize 4096);
-- bytes 100–4095 are zero padding.
-- We check pageCount and view.length via the parsed Image without calling
-- toPageColl, avoiding full 4096-byte leaf reduction.
-- -------------------------------------------------------------------------

private def source4096 : Bytes :=
  let hdr : ByteArray := ⟨#[
    83, 81, 76, 105, 116, 101, 32, 102, 111, 114, 109, 97, 116, 32, 51, 0,  -- magic
    16, 0, 1, 1, 0, 64, 32, 32,     -- bytes 16–17: 0x10 0x00 = big-endian 4096
    0, 0, 0, 1,  0, 0, 0, 1,  0, 0, 0, 0,  0, 0, 0, 0,                      -- 24–39
    0, 0, 0, 0,  0, 0, 0, 1,  0, 0, 0, 0,  0, 0, 0, 0,                      -- 40–55
    0, 0, 0, 1,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,                      -- 56–71
    0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,  0, 0, 0, 0,          -- 72–91
    0, 0, 0, 1,  0, 0, 0, 0                                                  -- 92–99
  ]⟩
  ⟨hdr ++ ByteArray.mk ((List.replicate 3996 (0 : UInt8)).toArray)⟩

-- parse? succeeds for the 4096-byte image
example : (parse? source4096).isSome = true := by decide +kernel

-- Generic header read over the ByteArray-backed view avoids page materialization.
example : (Header.read? (View.ofByteArray source4096.data)).map (·.pageSize) = some 4096 := by
  decide +kernel

-- pageSize is 4096
example : (parse? source4096).map (·.header.pageSize) = some 4096 := by decide +kernel

-- pageCount is 1 (collection size, no page materialization)
example : (parse? source4096).map (·.pageCount) = some 1 := by decide +kernel

-- Page 1 view has length 4096 (sentinel-only: no data-section byte reduction)
-- Avoid |> here: its precedence is below = so a |>.f b = c parses as a |> (.f b = c).
example : ((parse? source4096).bind (·.page? 1)).map (·.length) = some 4096 := by
  decide +kernel

-- -------------------------------------------------------------------------
-- Abstract 4096 image statements
--
-- `toPageColl_size` and `toPageColl_get_toList` hold for any valid image.
-- -------------------------------------------------------------------------

-- `toPageColl_size` holds for any valid image regardless of page size.
example (image : Image) (_h : image.header.pageSize = 4096) :
    image.toPageColl.size = image.pageCount :=
  Image.toPageColl_size image

-- For any valid page, its KBytesPage PageLike.toList agrees with the view materialization.
example (image : Image) (_h : image.header.pageSize = 4096)
    (view : View) (hv : image.page? 1 = some view) :
    PageLike.toList (image.toPageColl.toList[0]'(by
        have hsize := Image.toPageColl_size image
        have hk : 0 < image.pageCount := by
          have := (Image.page?_spec image 1 view hv).2.1; omega
        -- rw [← KTokens.size_eq] rewrites toList.length to size, then omega closes.
        rw [← KTokens.size_eq]; omega)) =
      view.materialize.toList := by
  obtain ⟨_, hlist⟩ := Image.toPageColl_get_toList image 0 (by
    have := (Image.page?_spec image 1 view hv).2.1; omega) view hv
  exact hlist

-- -------------------------------------------------------------------------
-- Axiom audits
-- -------------------------------------------------------------------------

#print axioms kbytesPageOfList_toList
#print axioms Image.toPageColl_size
#print axioms Image.toPageColl_get_toList
#print axioms Image.toPageColl_get_get

end Silmaril.Formats.Sqlite.File
