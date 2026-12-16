module

public import Silmaril.Dwarf.Wire.Defs

/-! # File checksum for DW_LNCT_MD5 (RFC 1321 §§3.1–3.5)

This byte calculation checks a producer field. It does not establish
source identity or require any assumption of collision resistance.
-/

@[expose] public section
namespace Silmaril.Dwarf.Line.Digest

/-- Floor of 2^32 times the absolute sine of the one-based step number. -/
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

def shifts : Array UInt32 := #[7,12,17,22, 5,9,14,20, 4,11,16,23, 6,10,15,21]

structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

def round (words : Array UInt32) (s : State) (i : Nat) : State :=
  let ⟨a, b, c, d⟩ := s
  let (mix, j) := match i / 16 with
    | 0 => ((b &&& c) ||| ((~~~b) &&& d), i)
    | 1 => ((d &&& b) ||| ((~~~d) &&& c), 5 * i + 1)
    | 2 => (b ^^^ c ^^^ d, 3 * i + 5)
    | _ => (c ^^^ (b ||| (~~~d)), 7 * i)
  let x := a + mix + constants[i]?.getD 0 + words[j % 16]?.getD 0
  let k := shifts[4 * (i / 16) + i % 4]?.getD 0
  ⟨d, b + ((x <<< k) ||| (x >>> (32 - k))), b, c⟩

def block (bytes : List UInt8) (s : State) : State :=
  let words := (List.range 16).map fun i =>
    UInt32.ofNat (Wire.decode .little ((bytes.drop (4 * i)).take 4))
  let t := (List.range 64).foldl (round words.toArray) s
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d⟩

def blocks : Nat → List UInt8 → State → State
  | 0, _, s => s
  | n + 1, bytes, s => blocks n (bytes.drop 64) (block bytes s)

/-- Digest in wire order. The length suffix is modulo 2^64. -/
def md5 (bytes : List UInt8) : List UInt8 :=
  let pad := (119 - bytes.length % 64) % 64
  let input := bytes ++ [128] ++ List.replicate pad 0 ++ Wire.encode .little 8 (8 * bytes.length)
  let s := blocks (input.length / 64) input ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476⟩
  [s.a, s.b, s.c, s.d].flatMap fun w => Wire.encode .little 4 w.toNat

end Silmaril.Dwarf.Line.Digest
