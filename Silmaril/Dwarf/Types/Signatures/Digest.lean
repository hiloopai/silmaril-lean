module

public import Silmaril.Dwarf.Wire.Defs

/-! # Pure MD5 for DWARF type identification (RFC 1321 §3) -/

@[expose] public section
namespace Silmaril.Dwarf.Types.Signatures.MD5

/-- The registers wrap at 32 bits. Block words and the length suffix are little-endian. -/
structure Registers where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

def initial : Registers := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476⟩

/-- Integer parts of 2^32 times the absolute sine of 1 through 64 radians. -/
def constants : Array UInt32 := #[
  0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee,
  0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
  0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be,
  0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
  0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa,
  0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
  0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed,
  0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
  0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c,
  0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
  0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05,
  0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
  0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039,
  0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
  0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1,
  0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

def shifts : Array UInt32 := #[7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21]

def step (words : Array UInt32) (s : Registers) (i : Nat) : Registers :=
  let ⟨a, b, c, d⟩ := s
  let (mix, j) := match i / 16 with
    | 0 => ((b &&& c) ||| (~~~b &&& d), i)
    | 1 => ((d &&& b) ||| (~~~d &&& c), (5 * i + 1) % 16)
    | 2 => (b ^^^ c ^^^ d, (3 * i + 5) % 16)
    | _ => (c ^^^ (b ||| ~~~d), (7 * i) % 16)
  let x := a + mix + words.getD j 0 + constants.getD i 0
  let r := shifts.getD (i / 16 * 4 + i % 4) 0
  ⟨d, b + ((x <<< r) ||| (x >>> (32 - r))), b, c⟩

def compress (s : Registers) (bytes : List UInt8) : Registers :=
  let words := ((List.range 16).map fun j =>
    UInt32.ofNat (Wire.decode .little ((bytes.drop (4 * j)).take 4))).toArray
  let t := (List.range 64).foldl (step words) s
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d⟩

def pad (bytes : List UInt8) : List UInt8 :=
  let n := bytes.length
  bytes ++ [0x80] ++ List.replicate ((119 - n % 64) % 64) 0 ++ Wire.encode .little 8 (8 * n)

def blocks (s : Registers) (bytes : List UInt8) : Nat → Registers
  | 0 => s
  | count + 1 => blocks (compress s (bytes.take 64)) (bytes.drop 64) count

def digest (bytes : List UInt8) : List UInt8 :=
  let padded := pad bytes
  let s := blocks initial padded (padded.length / 64)
  [s.a, s.b, s.c, s.d].flatMap (fun w => Wire.encode .little 4 w.toNat)

/-- Last eight digest octets in digest order. Interpret these using the reader's byte order. -/
def signature (order : Wire.Endian) (bytes : List UInt8) : Nat :=
  Wire.decode order ((digest bytes).drop 8)

end Silmaril.Dwarf.Types.Signatures.MD5
