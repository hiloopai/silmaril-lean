module

public import Silmaril.Formats.Parquet.PageBody.Collection.Body.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms

/-! Kernel-checked V2 page bodies through the default checked dispatch
`payload` (the existing `Payload.decode`), lifted by `bodyWith` and carried to
`Holds`.

The value suffix is the GNU gzip `hello` member (`PageBody.gzip_gnu_hello`)
behind a raw two-byte level prefix, in a GZIP (2) column:

- `is_compressed = true`: the suffix is GZIP-decoded and the prefix is kept raw.
- `is_compressed = false`: the suffix is stored raw and read as codec 0, even
  though the column codec is GZIP.
- A stored body whose length differs from the declared compressed size is
  rejected before any decoding. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody.Examples

open Silmaril.Formats.Parquet.PageBody

/-- Limits large enough for the examples. -/
def demoLimits : ScalarPage.Limits := ⟨1024, 1024, ⟨64, 64⟩, 64⟩

/-- `hello`. -/
def hello : List UInt8 := [0x68, 0x65, 0x6c, 0x6c, 0x6f]

/-- GNU gzip's `hello` member. -/
def helloGzip : List UInt8 := [0x1f, 0x8b, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x03, 0xcb, 0x48, 0xcd,
  0xc9, 0xc9, 0x07, 0x00, 0x86, 0xa6, 0x10, 0x36, 0x05, 0x00, 0x00, 0x00]

/-- The successful result is `target`, as a Boolean the kernel can evaluate. -/
def okIs {ε : Type} (x : Except ε Expanded) (target : Expanded) : Bool :=
  match x with
  | .ok e => e == target
  | .error _ => false

theorem eq_of_okIs {ε : Type} {x : Except ε Expanded} {target : Expanded} (h : okIs x target = true) :
    x = .ok target := by
  cases x <;> simp_all [okIs]

/-- Compressed V2: the GZIP suffix decodes to `hello`; the level prefix stays raw. -/
theorem gzip_v2 :
    bodyWith payload demoLimits 2 ⟨27, 7⟩ (.v2 0 1 0 2 (some true)) ([0x02, 0x00] ++ helloGzip) =
      .ok (.v2 [0x02, 0x00] hello) :=
  eq_of_okIs (by decide +kernel)

/-- The compressed V2 page satisfies the original page-body relation. -/
theorem gzip_v2_holds :
    Holds 2 ⟨27, 7⟩ (.v2 0 1 0 2 (some true)) ([0x02, 0x00] ++ helloGzip) (.v2 [0x02, 0x00] hello) :=
  (holdsWith_table_iff _ _ _ _ _).mp (bodyWith_sound payload demoLimits _ _ _ _ gzip_v2)

/-- `is_compressed = false` in a GZIP column: the suffix is read raw, as codec 0. -/
theorem raw_v2 :
    bodyWith payload demoLimits 2 ⟨7, 7⟩ (.v2 0 1 0 2 (some false)) ([0x02, 0x00] ++ hello) =
      .ok (.v2 [0x02, 0x00] hello) :=
  eq_of_okIs (by decide +kernel)

/-- The raw V2 page satisfies the original page-body relation. -/
theorem raw_v2_holds :
    Holds 2 ⟨7, 7⟩ (.v2 0 1 0 2 (some false)) ([0x02, 0x00] ++ hello) (.v2 [0x02, 0x00] hello) :=
  (holdsWith_table_iff _ _ _ _ _).mp (bodyWith_sound payload demoLimits _ _ _ _ raw_v2)

/-- A stored body of the wrong length is rejected before decoding. -/
theorem wrong_length :
    bodyWith payload demoLimits 2 ⟨8, 7⟩ (.v2 0 1 0 2 (some false)) ([0x02, 0x00] ++ hello) =
      .error .storedLength := rfl

end Silmaril.Formats.Parquet.PageBody.Examples
