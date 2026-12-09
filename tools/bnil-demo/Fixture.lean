module

public import Lean.Data.Json

namespace BnilDemo.Fixture

-- The tool package has no Mathlib dependency. These executable rounds use the
-- ByteArray approach of BinaryImage.sha256Meta for checking the fixture pins.
private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def rotate (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def sha256 (bytes : ByteArray) : String := Id.run do
  let mut padded := bytes.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0
  for i in [:8] do
    padded := padded.push ((bytes.size * 8) >>> (8 * (7 - i))).toUInt8
  let mut hash : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for block in [:padded.size / 64] do
    let mut schedule : Array UInt32 := #[]
    for t in [:16] do
      let offset := 64 * block + 4 * t
      let word := (padded[offset]!.toUInt32 <<< 24) ||| (padded[offset + 1]!.toUInt32 <<< 16) |||
        (padded[offset + 2]!.toUInt32 <<< 8) ||| padded[offset + 3]!.toUInt32
      schedule := schedule.push word
    for t in [16:64] do
      let x := schedule[t - 15]!
      let y := schedule[t - 2]!
      let s0 := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
      let s1 := rotate y 17 ^^^ rotate y 19 ^^^ (y >>> 10)
      schedule := schedule.push (schedule[t - 16]! + s0 + schedule[t - 7]! + s1)
    let mut a := hash[0]!
    let mut b := hash[1]!
    let mut c := hash[2]!
    let mut d := hash[3]!
    let mut e := hash[4]!
    let mut f := hash[5]!
    let mut g := hash[6]!
    let mut h := hash[7]!
    for t in [:64] do
      let sum1 := rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25
      let choose := (e &&& f) ^^^ (~~~e &&& g)
      let temp1 := h + sum1 + choose + roundConstants[t]! + schedule[t]!
      let sum0 := rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22
      let major := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + sum0 + major
    hash := hash.zipWith (· + ·) #[a, b, c, d, e, f, g, h]
  return String.join (hash.toList.map fun word =>
    let digits := Nat.toDigits 16 word.toNat
    String.ofList (List.replicate (8 - digits.length) '0' ++ digits))

private def readChecked (dir : System.FilePath) (file pin : String) : IO ByteArray := do
  let bytes ← IO.FS.readBinFile (dir / file)
  let actual := sha256 bytes
  unless actual == pin do
    throw (IO.userError s!"SHA-256 mismatch for {file}: expected {pin}, got {actual}")
  return bytes

/-- Check the existing manifest, then parse the exact bytes whose digest matched. -/
public def read (dir : System.FilePath) : IO Lean.Json := do
  let manifest ← IO.FS.readFile (dir / "SHA256SUMS")
  let entries := manifest.splitOn "\n" |>.filter (!·.isEmpty)
  let [elf, json] := entries | throw (IO.userError "expected exactly two fixture checksum pins")
  let [elfPin, "varint"] := elf.splitOn "  " | throw (IO.userError "missing varint ELF checksum pin")
  let [jsonPin, "varint.json"] := json.splitOn "  " | throw (IO.userError "missing varint JSON checksum pin")
  let _ ← readChecked dir "varint" elfPin
  let bytes ← readChecked dir "varint.json" jsonPin
  let some text := String.fromUTF8? bytes | throw (IO.userError "fixture is not UTF-8")
  IO.ofExcept (Lean.Json.parse text)

end BnilDemo.Fixture
