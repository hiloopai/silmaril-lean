module

public import Silmaril.Wasm.Wax.Full.Elab.Infer.Defs

@[expose] public section

/-! # Numeric literal classification

How the typer picks a literal's starting type (`instruction`, cases `Int s` and
`Float s`, in `src/lib-wax/typing.ml`; `Misc.is_float32` in `src/lib-wasm/misc.ml`).
A literal is unsigned (the sign is a separate `-`):
* An integer literal is read by `Int64.of_string`: `0x…` as hex, otherwise as an
  unsigned decimal, `_` separators allowed. Up to `0xFFFFFFFF` it is a `number`. Up to
  `2⁶⁴ - 1` it is a `largeInt`. Beyond that it is classified as a float literal.
* A float literal is a `float` when it is a valid `f32`. Otherwise it is an `f64`.
  A finite literal is a valid `f32` iff it does not round to infinity: its exact value
  is below `2¹²⁸ - 2¹⁰³`, the midpoint between the largest finite `f32` and `2¹²⁸`,
  which rounds to even, hence to infinity. `inf` and `nan` are valid, and so is
  `nan:0x…` with a payload of at most 23 bits.

The value is compared exactly, with natural-number arithmetic. A literal is rejected
for its exponent alone when that exponent puts it far above the threshold.
-/

namespace Silmaril.Wasm.Wax.Full.Elab.Literal

def digitVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Digits in `base`, `_` skipped; `none` if empty or a digit is invalid. -/
def digits (base : Nat) (cs : List Char) : Option Nat :=
  let ds := cs.filter (· != '_')
  if ds.isEmpty then none else
  ds.foldlM (fun acc c => (digitVal c).bind fun d => if d < base then some (acc * base + d) else none) 0

/-- `Int64.of_string` on an unsigned literal (`0x` hex, else `0u` decimal), as a natural
number, if it fits 64 bits. -/
def int64? (s : String) : Option Nat :=
  let v := match s.toList with
    | '0' :: 'x' :: r | '0' :: 'X' :: r => digits 16 r
    | r => digits 10 r
  v.bind fun n => if n < 2 ^ 64 then some n else none

/-- `m · base^e` as an exact fraction `num / den`. -/
def scaled (m base : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (m * base ^ e.toNat, 1) else (m, base ^ (-e).toNat)

/-- The f32 overflow threshold `2¹²⁸ - 2¹⁰³`. -/
def f32Limit : Nat := 2 ^ 128 - 2 ^ 103

/-- A signed decimal exponent, `_` allowed. -/
def expo (cs : List Char) : Option Int :=
  match cs with
  | '+' :: r => (digits 10 r).map Int.ofNat
  | '-' :: r => (digits 10 r).map fun n => -(n : Int)
  | r => (digits 10 r).map Int.ofNat

/-- Split at the first character satisfying `p`. -/
def splitAt (p : Char → Bool) (cs : List Char) : List Char × Option (List Char) :=
  match cs.span (!p ·) with
  | (a, _ :: b) => (a, some b)
  | (a, []) => (a, none)

/-- The exact value of a finite float literal as `(mantissa, base, exponent)`. -/
def finiteParts (s : String) : Option (Nat × Nat × Int) :=
  match s.toList with
  | '0' :: 'x' :: r | '0' :: 'X' :: r =>
    let (body, e) := splitAt (fun c => c == 'p' || c == 'P') r
    let (ip, fp) := splitAt (· == '.') body
    let fp := (fp.getD []).filter (· != '_')
    let ip := ip.filter (· != '_')
    let m := digits 16 (ip ++ fp) <|> (if ip.isEmpty && fp.isEmpty then none else some 0)
    let e := match e with | some e => expo e | none => some 0
    m.bind fun m => e.map fun e => (m, 2, e - 4 * fp.length)
  | r =>
    let (body, e) := splitAt (fun c => c == 'e' || c == 'E') r
    let (ip, fp) := splitAt (· == '.') body
    let fp := (fp.getD []).filter (· != '_')
    let ip := ip.filter (· != '_')
    let m := digits 10 (ip ++ fp)
    let e := match e with | some e => expo e | none => some 0
    m.bind fun m => e.map fun e => (m, 10, e - fp.length)

/-- `Misc.is_float32`: the literal is a valid `f32`. -/
def isFloat32 (s : String) : Bool :=
  if s == "inf" || s == "nan" then true
  else if s.startsWith "nan:0x" then
    match digits 16 (s.toList.drop 6) with
    | some p => p != 0 && p < 2 ^ 23
    | none => false
  else match finiteParts s with
    | none => false
    | some (m, b, e) =>
      if m == 0 then true
      -- A coarse bound first: `m · bᵉ ≥ bᵉ`, and the threshold is below 2¹²⁸.
      else if e > 200 then false
      -- With a non-positive exponent the value is at most the mantissa.
      else if e ≤ 0 && m < f32Limit then true
      else
        let (n, d) := scaled m b e
        n < f32Limit * d

/-- The lattice type of a float literal (`float_literal_lattice`). -/
def floatType (s : String) : InferredType :=
  if isFloat32 s then .float else .valtype f64

/-- The lattice type of an integer literal. -/
def intType (s : String) : InferredType :=
  match int64? s with
  | none => floatType s
  | some v => if v > 0xFFFFFFFF then .largeInt else .number

end Silmaril.Wasm.Wax.Full.Elab.Literal
