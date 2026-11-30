module

public import Silmaril.Formats.Sqlite.DateTime.Defs

/-! SQLite 3.54.1 decimal input and the floating-point formats used by the
date/time scalars. This models the bounded significand and conversion steps
in `util.c` and the relevant numeric paths in `printf.c`. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Pure

namespace Number

private def pow10to2 (p : Int) : Int := p * 108853 / 32768

/-- Normalized fixed-point value of a power of ten. SQLite's table entries
are rounded to 96 bits, except for the truncated entry for −1 and the
exact 64-bit base entries for 0 through 26. -/
private def scaledPower (p : Int) (bits : Nat) (round : Bool) : Nat :=
  let shift := (bits : Int) - 1 - pow10to2 p
  let num := 10^p.toNat <<< shift.toNat
  let den := 10^(-p).toNat <<< (-shift).toNat
  (num + (if round then den / 2 else 0)) / den

private def basePowers : Array Nat :=
  (List.range 27).toArray.map fun (p : Nat) => scaledPower p 64 false

private def scalePowers : Array Nat :=
  (List.range 26).toArray.map fun (i : Nat) =>
    if i == 13 then scaledPower (-1) 96 false
    else scaledPower (((i : Int) - 13) * 27) 96 true

/-- Reconstruct the exact pair returned by SQLite's `powerOfTen`. The
refinement discards the low 64 product bits before normalizing. -/
private def powerOfTen (p : Int) : Nat × Nat :=
  if p == -1 then (scalePowers[13]! >>> 32, scalePowers[13]! % 2^32)
  else if 0 ≤ p && p < 27 then (basePowers[p.toNat]!, 0)
  else
    let scale := scalePowers[(p / 27 + 13).toNat]!
    let rem := (p % 27).toNat
    let power := if rem == 0 then scale else scale * basePowers[rem]! >>> 64
    let power := if power < 2^95 then (power <<< 1) + 1 else power
    (power >>> 32, power % 2^32)

/-- SQLite's `sqlite3Fp10Convert2` for the nonnegative significands used
by its parser and formatter. The middle-word comparison is unsigned. -/
def fromDecimal (d : Nat) (p : Int) : Float.Model := Id.run do
  if d == 0 || p < -348 then return Float.Model.ofNat 0
  let infinity := Float.Model.ofBits 0x7ff0000000000000
  if p > 347 then return infinity
  let b := d.log2 + 1
  let lp := pow10to2 p
  let exp := 53 - (b : Int) - lp
  if exp ≥ 1130 then return Float.Model.ofNat 0
  let exp := min exp 1074
  let shift := (-(exp - (64 - (b : Int)) + lp + 3)).toNat
  let (high, low) := powerOfTen p
  let x := d <<< (64 - b)
  let product := x * (high + if low == 0 then 0 else 1)
  let hi := product >>> 64
  let mid1 := (product >>> 32) % 2^32
  let mid2 := if low == 0 then 0 else x * (2^32 - 1 - low) >>> 64
  let (hi, sticky) :=
    if hi % (2^shift) == 0 then
      (hi - (if mid1 < mid2 then 1 else 0), if (mid1 + 2^32 - mid2) % 2^32 > 1 then 1 else 0)
    else (hi, 1)
  let u := (hi >>> shift) ||| sticky
  let adjust := u ≥ 2^55 - 2
  let u := if adjust then (u >>> 1) ||| (u % 2) else u
  let exp := if adjust then exp - 1 else exp
  let m := (u + 1 + ((u >>> 2) % 2)) >>> 2
  if exp ≤ -972 then return infinity
  let bits := if m.testBit 52 then m - 2^52 + ((1075 - exp).toNat <<< 52) else m
  return Float.Model.ofBits bits.toUInt64

private def digit (c : Char) : Nat := c.toNat - '0'.toNat

private def sign : List Char → Bool × List Char
  | '-' :: rest => (true, rest)
  | '+' :: rest => (false, rest)
  | rest => (false, rest)

private def significandLimit : Nat := (2^64 - 1 - 9) / 10

/-- Accept exactly the successful full-consumption branch of `sqlite3AtoF`.
Extra integer digits increment the scale. Extra fraction digits are skipped. -/
def parseDecimal (input : List Char) : Option Float.Model := do
  let (negative, input) := sign (input.dropWhile Internal.isSpace)
  let whole := input.takeWhile Char.isDigit
  let rest := input.dropWhile Char.isDigit
  let (frac, rest) := match rest with
    | '.' :: rest => (rest.takeWhile Char.isDigit, rest.dropWhile Char.isDigit)
    | _ => ([], rest)
  if whole.isEmpty && frac.isEmpty then none else
    let (m, p) := whole.foldl (fun (m, p) c =>
      if m < significandLimit then (10 * m + digit c, p) else (m, p + 1)) (0, (0 : Int))
    let (m, p) := frac.foldl (fun (m, p) c =>
      if m < significandLimit then (10 * m + digit c, p - 1) else (m, p)) (m, p)
    let (e, rest) ← match rest with
      | 'e' :: rest | 'E' :: rest => do
        let (negative, rest) := sign rest
        let digits := rest.takeWhile Char.isDigit
        if digits.isEmpty then none else
          let e := digits.foldl (fun e c => if e < 10000 then e * 10 + digit c else 10000) 0
          some (if negative then -(e : Int) else e, rest.dropWhile Char.isDigit)
      | _ => some (0, rest)
    if !(rest.dropWhile Internal.isSpace).isEmpty then none else
      let r := fromDecimal m (p + e)
      some (if negative then -r else r)

private def pow2to10 (e : Int) : Int := e * 78913 / 262144

/-- Initial decimal digits from `sqlite3Fp2Convert10`. Eighteen digits use
the source's extra bit and round-to-even carry rule. -/
private def decimalDigits (bits : UInt64) (n : Nat) : Nat × Int :=
  let mantissa := bits.toNat % 2^52
  let exp := (bits.toNat >>> 52) % 2048
  let (m, e) :=
    if exp == 0 then
      let shift := 63 - mantissa.log2
      (mantissa <<< shift, -1074 - (shift : Int))
    else ((mantissa <<< 11) + 2^63, (exp : Int) - 1086)
  let p := (n : Int) - 1 - pow2to10 (e + 63)
  let h := (m * (powerOfTen p).1) >>> 64
  let shift := -(e + pow10to2 p + 1)
  let d := if n == 18 then
    let h := h >>> (shift - 1).toNat
    (h + (if h % 2 == 1 then 2 else 0)) >>> 1
  else h >>> shift.toNat
  (d, -p)

private def stripZeros (s : List Char) : List Char :=
  (s.reverse.dropWhile (· == '0')).reverse

private def zeros (n : Nat) : List Char := List.replicate n '0'

private def decimalValue (s : List Char) : Nat := s.foldl (fun n c => n * 10 + digit c) 0

/-- SQLite's 17-digit alternate form attempts a shorter round-trip when
the decimal conversion has a carry or a run of zeros. -/
private def shorten (r : Float.Model) (digits : List Char) (exp point : Int) : Nat := Id.run do
  let n := digits.length
  let (k, v) ←
    if digits[15]? == some '9' && digits[14]? == some '9' then
      let head := (digits.take 14).reverse.dropWhile (· == '9') |>.reverse
      pure (head.length, decimalValue head + 1)
    else if point ≥ n || (digits.drop 13).take 3 == ['0', '0', '0'] then
      let head := stripZeros (digits.take 13)
      pure (head.length, decimalValue head)
    else return 17
  return if fromDecimal v (exp + (n : Int) - k) == r then k + 1 else 17

/-- The decimal point position and trimmed digits returned by the finite
branch of `sqlite3FpDecode`. A nonpositive rounder denotes fixed places. -/
private def decode (r : Float.Model) (rounder : Int) (maxDigits : Nat) : List Char × Int := Id.run do
  if r == Float.Model.ofNat 0 then return (['0'], 1)
  let requested := if rounder ≤ 0 || rounder ≥ 18 then 18 else rounder.toNat + 1
  let (d, exp) := decimalDigits r.toBits requested
  let mut digits := (toString d).toList
  let mut point : Int := (digits.length : Int) + exp
  let mut n := if rounder ≤ 0 then point - rounder else rounder
  if rounder ≤ 0 && n == 0 && digits.head?.any (· ≥ '5') then
    n := 1
    digits := '0' :: digits
    point := point + 1
  if n > 0 && (n < digits.length || digits.length > maxDigits) then
    let keep := min n.toNat maxDigits
    let keep := if keep == 17 then shorten r digits exp point else keep
    let rounded := decimalValue (digits.take keep) + if digits[keep]?.any (· ≥ '5') then 1 else 0
    digits := (toString rounded).toList
    if digits.length > keep then point := point + 1
  return (stripZeros digits, point)

private def fixedDigits (digits : List Char) (point : Int) (precision : Nat)
    (forcePoint : Bool) : String :=
  let whole := if point ≤ 0 then ['0'] else
    digits.take point.toNat ++ zeros (point.toNat - digits.length)
  let after := zeros (-point).toNat ++ digits.drop point.toNat
  let fraction := after.take precision ++ zeros (precision - after.length)
  String.ofList (whole ++ if precision > 0 || forcePoint then '.' :: fraction else [])

/-- SQLite's `%.16g` (Julian day) and `%!.17g` (REAL to SQL text). -/
def generalWithReserve (r : Float.Model) (alternate : Bool) : String × Nat := Id.run do
  let negative := r < Float.Model.ofNat 0
  let signPrefix := if negative then "-" else ""
  if !r.isFinite then return (signPrefix ++ "Inf", 0)
  let precision : Nat := if alternate then 17 else 16
  let (digits, point) := decode (if negative then -r else r) precision (if alternate then 20 else 16)
  let exp := point - 1
  let scientific := exp < -4 || exp ≥ precision
  let places := if scientific then digits.length - 1 else (Int.ofNat digits.length - point).toNat
  let places := if alternate then max 1 places else places
  let mantissa := fixedDigits digits (if scientific then 1 else point) places alternate
  let suffix := if scientific then
    "e" ++ (if exp < 0 then "-" else "+") ++
      (if exp.natAbs < 10 then "0" else "") ++ toString exp.natAbs
    else ""
  let reserve : Nat := if scientific then precision + 9
    else exp.toNat + ((precision : Int) - 1 - exp).toNat + 10
  return (signPrefix ++ mantissa ++ suffix, reserve)

/-- SQLite's general conversion text, independent of accumulator capacity. -/
def general (r : Float.Model) (alternate : Bool) : String :=
  (generalWithReserve r alternate).1

/-- SQLite's three-place fixed output, used by `strftime` and `timediff`. -/
def fixed3WithReserve (r : Float.Model) (width : Nat) : String × Nat :=
  let negative := r < Float.Model.ofNat 0
  let (digits, point) := decode (if negative then -r else r) (-3) 16
  let text := fixedDigits digits point 3 true
  let padding := String.ofList (zeros (width - text.length - if negative then 1 else 0))
  ((if negative then "-" else "") ++ padding ++ text, (point - 1).toNat + 13 + width)

/-- The fixed conversion text without a field width. -/
def fixed3 (r : Float.Model) : String := (fixed3WithReserve r 0).1

end Number

def julianDay (jd : IJD) : Float.Model :=
  Float.Model.ofInt jd / Float.Model.ofInt msPerDay

def unixSeconds (jd : IJD) : Int := jd.tdiv 1000 - unixEpoch.tdiv 1000

def unixSecondsSubsec (jd : IJD) : Float.Model :=
  Float.Model.ofInt (jd - unixEpoch) / Float.Model.ofNat 1000

/-- SQLite keeps the raw flag even if it also installs a valid-JD cache. -/
def setRawDateNumber (r : Float.Model) : DateState :=
  { rawSeconds := some r
    iJD := if Float.Model.ofNat 0 ≤ r && r < Float.Model.ofScientific 53734845 (-1) then
      some ((r * Float.Model.ofInt msPerDay + Float.Model.ofScientific 5 (-1)).toInt64.toInt) else none }

end Silmaril.Formats.Sqlite.DateTime.Pure
