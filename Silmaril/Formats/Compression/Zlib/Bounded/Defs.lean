module

public import Silmaril.Formats.Compression.Zlib.Basic

/-! Whole-member zlib inflation with an inclusive output-byte budget. -/

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib

/-- The first failure wins. An output limit can be reached before a malformed
suffix or bad checksum is seen. Neither error returns partial output. -/
inductive InflateError where
  | outputLimit
  | invalid
  deriving Repr, DecidableEq

namespace Bounded
open Deflate

abbrev State := Array UInt8 × LSBReader

@[inline] def growth : Token → Nat
  | .literal _ => 1
  | .lenDist len _ => len
  | .eob => 0

/-- Reserve the complete emission before the literal push or overlapping copy. -/
def symbols (budget : Nat) (li di : Array Nat) (lit dist : HuffmanTable) :
    Nat → LSBReader → Array UInt8 → Except InflateError State
  | 0, _, _ => .error .invalid
  | fuel + 1, r, out =>
    match readTokenIdx li di lit dist r out.size with
    | .error _ => .error .invalid
    | .ok (token, rest) =>
      if out.size + growth token > budget then .error .outputLimit else
      match emitToken out token rest with
      | .done bytes r' => .ok (bytes, r')
      | .more bytes r' => symbols budget li di lit dist fuel r' bytes

def huffman (budget : Nat) (lit dist : HuffmanTable) (r : LSBReader) (out : Array UInt8) :
    Except InflateError State :=
  symbols budget (decTable lit.entries) (decTable dist.entries) lit dist (r.bitsLeft + 1) r out

/-- Check LEN before copying even the first stored byte. Append directly to
the existing history so there is no temporary array of stored bytes. -/
def body (budget btype : Nat) (r : LSBReader) (out : Array UInt8) : Except InflateError State :=
  if btype = 0 then
    match storedHeader? r with
    | none => .error .invalid
    | some (len, rest) =>
      if out.size + len > budget then .error .outputLimit else
      match readStoredBytesArr out rest len with
      | .error _ => .error .invalid
      | .ok state => .ok state
  else if btype = 1 then
    match fixedLitLenTable, fixedDistTable with
    | some lit, some dist => huffman budget lit dist r out
    | _, _ => .error .invalid
  else if btype = 2 then
    match readDynamicTables r with
    | .error _ => .error .invalid
    | .ok (lit, dist, rest) => huffman budget lit dist rest out
  else .error .invalid

/-- Both the history and the budget persist across block boundaries. -/
def blocks (budget : Nat) : Nat → LSBReader → Array UInt8 → Except InflateError State
  | 0, _, _ => .error .invalid
  | fuel + 1, r, out =>
    match r.readBit with
    | none => .error .invalid
    | some (last, r1) =>
      match r1.readBits 2 with
      | none => .error .invalid
      | some (btype, r2) =>
        match body budget btype r2 out with
        | .error e => .error e
        | .ok (bytes, rest) =>
          if last then .ok (bytes, rest) else blocks budget fuel rest bytes

end Bounded

/-- Decode exactly one member under the same header, DEFLATE and Adler-32
policy as `zlibDecompress`. The budget bounds logical output length only.
Input storage, spare array capacity, Huffman tables and CPU time are separate. -/
def decompressBounded (budget : Nat) (bytes : ByteArray) : Except InflateError ByteArray :=
  match zlibCheckHeader bytes.data.toList with
  | none => .error .invalid
  | some input =>
    let r : LSBReader := { buffer := 0, count := 0, input, totalRead := 0 }
    match Bounded.blocks budget (r.bitsLeft + 1) r #[] with
    | .error e => .error e
    | .ok (out, rest) =>
      match rest.input with
      | [a, b, c, d] =>
        if be32Val a b c d = (adler32 ⟨out⟩).toNat then .ok ⟨out⟩ else .error .invalid
      | _ => .error .invalid

end Silmaril.Formats.Compression.Zlib
