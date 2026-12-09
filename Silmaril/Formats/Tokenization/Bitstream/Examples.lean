module

public import Silmaril.Formats.Tokenization.Bitstream.Thms
public import Silmaril.Formats.Compression.Deflate.Decompress
public import Silmaril.Formats.Compression.Bits.BitstreamLemmas

/-! Bounded checks against the actual RFC 1951 fixed-Huffman table and decoder.
No block or whole-format grammar/decoder equivalence is claimed here.
-/
@[expose] public section
namespace Silmaril.Formats.Tokenization.Bitstream.Examples
open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Deflate

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Fixed literal 65 (`A`): canonical code 0x71, read as `01110001`. -/
def literalA : Bits := [false, true, true, true, false, false, false, true]

theorem fixed_A_code : (fixedLitLenTable.bind (·.encodeSymbol 65)) = some (0x71, 8) := by
  decide

theorem fixed_A_bits : msbBits 0x71 8 = literalA := rfl
theorem external_A_bits : octetsMSB [0x71] = literalA := by decide

theorem literal_A_suffix (tail : Bits) : consumeLiteral literalA (literalA ++ tail) = some tail :=
  consumeLiteral_eq_some.mpr rfl

/-- The LSB-packed wire byte is 0x8e, not the external MSB-view octet 0x71.
The actual fixed decoder consumes eight bits and preserves the next octet. -/
theorem fixed_A_read :
    (fixedLitLenTable.bind fun table =>
      (table.readSymbolLSB ⟨0, 0, [0x8e, 0xa5], 0⟩).map fun (symbol, after) =>
        (symbol, after.totalRead, after.buffer, after.count, after.input)) =
      some (65, 8, 0, 0, [0xa5]) := by decide

/-- Fixed end-of-block symbol 256 is seven zero bits. The high wire bit stays unread. -/
theorem fixed_end_read :
    (fixedLitLenTable.bind fun table =>
      (table.readSymbolLSB ⟨0, 0, [0x80, 0xa5], 0⟩).map fun (symbol, after) =>
        (symbol, after.totalRead, after.buffer, after.count, after.input)) =
      some (256, 7, 1, 1, [0xa5]) := by decide

theorem fixed_A_truncated :
    (fixedLitLenTable.bind fun table => table.readSymbolLSB ⟨0x0e, 4, [], 0⟩).isNone = true := by
  decide

/-- Repeated symbols are requested explicitly; this is not a Huffman lexer. -/
theorem two_literals (tail : Bits) :
    consumeList (fun _ : Unit => consumeLiteral literalA) [(), ()]
      (literalA ++ literalA ++ tail) = some tail := by
  simpa [encodeList] using consumeList_encode_append (fun _ : Unit => literalA) [(), ()] tail

/-- Existing EBNF terminals can describe a two-bit binary tag with no new grammar type. -/
def tag : Grammar.Ebnf.Expr Bool Unit := .sequence (.terminal false) (.terminal true)

theorem tag_consumes (tail : Bits) :
    Postfix (grammar (fun _ : Unit => .empty) tag) ([false, true] ++ tail) tail :=
  ⟨[false, true], .sequence (.terminal false) (.terminal true), rfl⟩

theorem literal_truncated : consumeLiteral literalA (literalA.take 7) = none := by decide
theorem wrong_prefix : consumeLiteral literalA [true] = none := by decide
theorem empty_spelling : consumeLiteral [] [true] = some [true] := rfl
theorem oversize_count : ¬ Count (fun _ => True) [true] 2 := by simp [Count]

/-- For a partial final octet the caller must preserve the exact bit length. -/
theorem lsb_order_differs : bytesBits [0x71] ≠ octetsMSB [0x71] := by decide

end Silmaril.Formats.Tokenization.Bitstream.Examples
