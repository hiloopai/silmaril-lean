module

public import Silmaril.Formats.Parquet.Page.Header.Wire.Converse.Thms
public import Silmaril.Formats.Parquet.Page.Header.Wire.Examples
public import Silmaril.Formats.ThriftCompact.Wire.Converse.Thms
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs

/-! Both sides of the converse's admission condition.

- **Covered.** The fixture's actual 24-byte V2 header. `readHeaderPrefix_converse`
  recovers `HeaderV2Wire` from the reader's result. The admission condition is
  discharged by `FieldsWire.not_reaches`.
- **Not covered.** The same header with an `i8` field (`13 07`) inside its
  `statistics` struct. The reader skips the field and accepts the 26-byte
  header, which kernel evaluation confirms. The field reaches an unsupported
  type, so the converse makes no claim about it. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Page.HeaderWire.ConverseExamples

open ThriftCompact ThriftCompact.Wire
open Silmaril.Formats.Parquet.Page.HeaderWire.Examples

/-- The covered header: the reader's result alone gives the relation. -/
theorem covered : ∃ bytes rest, pageBytes = bytes ++ rest ∧ 24 = bytes.length ∧
    HeaderV2Wire {} bytes header := by
  have := readHeaderPrefix_converse read_page rfl (by
    rw [Bytes.toList_ofList, pageBytes]
    exact headerBytes_wire.not_reaches _)
  simpa using this

/-- The header with an `i8` field inside `statistics`, then the page payload. -/
def i8Window : List UInt8 :=
  [0x15, 0x06, 0x15, 0x10, 0x15, 0x10, 0x5c,
    0x15, 0x04, 0x15, 0x00, 0x15, 0x04, 0x15, 0x00, 0x15, 0x00, 0x15, 0x00,
    0x12, 0x1c, 0x13, 0x07, 0x00, 0x00,
    0x00,
    0x01, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff]

private def readsAs (window : List UInt8) (expected : Header) (length : Nat) : Bool :=
  match readHeaderPrefix {} (Bytes.ofList window) with
  | .ok (actual, consumed) => actual == expected && consumed == length
  | .error _ => false

/-- The reader accepts it with the fixture's typed header. -/
example : readsAs i8Window header 26 = true := by decide +kernel

private theorem i32 {previous : Int} {byte octet : UInt8} {rest : List UInt8} (value : Int)
    (side : byte.toNat = 16 * 1 + 5 ∧ octet.toNat = zigzag value ∧ zigzag value < 128 ∧
      (-32768 ≤ previous + 1 ∧ previous + 1 < 32768) ∧ -2147483648 ≤ value ∧ value < 2147483648)
    (later : ReachesUnsupported .canonical (previous + (1 : Nat)) rest) :
    ReachesUnsupported .canonical previous (byte :: octet :: rest) :=
  .after (header := [byte]) (payload := [octet]) (value := .int .i32 value)
    (.short side.1 (by omega) (by simp [Value.tag]) side.2.2.2.1)
    (.int .i32 (VarintWire.single side.2.1 side.2.2.1)
      (by simp [Width.byteCount, Width.bits]) side.2.2.2.2) later

/-- But it reaches an unsupported field type, so the converse does not apply. -/
theorem i8_reaches : ReachesUnsupported .canonical 0 i8Window := by
  refine i32 3 (by decide) <| i32 8 (by decide) <| i32 8 (by decide) ?_
  refine .inside (header := [0x5c]) (id := 8) (.short (delta := 5) (by decide) (by decide)
    (by decide) (by decide)) ?_
  refine i32 2 (by decide) <| i32 0 (by decide) <| i32 2 (by decide) <| i32 0 (by decide) <|
    i32 0 (by decide) <| i32 0 (by decide) ?_
  refine .after (header := [0x12]) (payload := []) (value := .bool false)
    (.short (delta := 1) (by decide) (by decide) (by decide) (by decide)) (.bool false) ?_
  refine .inside (header := [0x1c]) (.short (delta := 1) (by decide) (by decide) (by decide)
    (by decide)) ?_
  exact .here (header := [0x13]) (tag := 3) (.short (delta := 1) (by decide) (by decide)
    (by decide) (by decide)) (by simp [UnsupportedTag])

end Silmaril.Formats.Parquet.Page.HeaderWire.ConverseExamples
