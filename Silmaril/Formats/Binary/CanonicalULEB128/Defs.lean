module

public import Silmaril.Formats.ThriftCompact.Defs

/-! Shortest-form DWARF ULEB128 restricted to unsigned 64-bit values. The
encoding follows [DWARF 5 §7.6 and Appendix C](https://dwarfstd.org/doc/DWARF5.pdf).
This profile requires the final payload group of a multi-octet value to be
nonzero. [WebAssembly Core 1.0 §5.2.2](https://www.w3.org/TR/2019/REC-wasm-core-1-20191205/#binary-int)
allows zero extension within its width-dependent byte limit.
-/

@[expose] public section

namespace Silmaril.Formats.Binary.CanonicalULEB128

inductive Error where
  /-- The input ends before a terminating byte and before the byte limit is reached. -/
  | truncated
  /-- The tenth byte continues or its terminating payload exceeds one. -/
  | overflow
  /-- A multi-octet encoding has a redundant high zero group. -/
  | noncanonical
  /-- A complete canonical value was followed by additional input. -/
  | trailingBytes
  deriving DecidableEq, Repr

/-- Least-significant seven-bit groups first, with a continuation bit on each
nonfinal octet. The canonical wire relation rules out redundant high groups. -/
def Wire (octets : List UInt8) (value : UInt64) : Prop :=
  ThriftCompact.VarintWire .canonical octets value.toNat ∧ octets.length ≤ 10

/-- Encode a `UInt64` in its shortest ULEB128 spelling. -/
def encode (value : UInt64) : Bytes :=
  Bytes.ofList (ThriftCompact.varintBytes value.toNat)

/-- Read one value at `offset` and return the first unread byte index. A tenth
continuation is an overflow even when it is the last available byte. The reader
reports truncation if an octet is unavailable before that limit. -/
def readPrefix (source : Bytes) (offset : Nat) : Except Error (UInt64 × Nat) :=
  match ThriftCompact.readVarint .i64 .canonical source offset with
  | .ok (value, next) => .ok (UInt64.ofNat value, next)
  | .error .truncated => .error .truncated
  | .error .noncanonicalVarint => .error .noncanonical
  -- The unsigned reader's remaining error is `varintOverflow`.
  | .error _ => .error .overflow

/-- Require exactly one value in the supplied bytes. -/
def readExact (source : Bytes) : Except Error UInt64 :=
  match readPrefix source 0 with
  | .error error => .error error
  | .ok (value, next) =>
    if next = source.length then .ok value else .error .trailingBytes

end Silmaril.Formats.Binary.CanonicalULEB128
