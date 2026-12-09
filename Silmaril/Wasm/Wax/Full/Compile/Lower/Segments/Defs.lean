module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Types.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs

@[expose] public section

/-! # Data segment contents and derived memory sizes

`lower_data_elem`, `lower_data_init` and `derive_min_pages` of
`src/lib-conversion/to_wasm.ml`, with `Misc.dataval_byte_length`,
`Misc.is_int{8,16,32,64}` and `Misc.is_float{32,64}` of `src/lib-wasm/misc.ml`, and
`type_data_element` of `src/lib-wax/typing.ml`
([ocsigen/wax](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047),
commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`).

A data segment's contents become text data elements:
* a byte string;
* a typed numeric run, whose values are kept as literal text;
* a run of `v128` constants.

Before lowering, every value of a run is checked against the run's element type
(`type_data_element`), with the reference's literal predicates:
* an integer reads as OCaml's `Int32.of_string` or `Int64.of_string` reads it, or
  failing that with the unsigned `0u` prefix;
* `i8` and `i16` values must also read as a signed 32-bit value in `[-2⁷, 2⁸)` or
  `[-2¹⁵, 2¹⁶)`;
* a float must round to a finite value at its width, unless it is `inf` or a `nan`
  with an in-range payload.

A `v128` lane group must have its shape's lane count.

A memory declared without limits gets a minimum that covers its active data segments
with literal offsets. That is the ceiling of the highest end of a segment divided by
the page size, and at least one page.
-/

namespace Silmaril.Wasm.Wax.Full.Lower

open Target

def vecShape : V128Shape → VecShape
  | .i8x16 => .i8x16 | .i16x8 => .i16x8 | .i32x4 => .i32x4 | .i64x2 => .i64x2
  | .f32x4 => .f32x4 | .f64x2 => .f64x2

/-- `lower_data_elem`. -/
def dataElem (remap : String → String) : DataElem → Text.DataValElem
  | .string b => .str ⟨b.toArray⟩
  | .run t vs => .numList (storageType remap t) (vs.map (·.desc))
  | .v128 vs => .v128List (vs.map fun v => ⟨vecShape v.desc.shape, v.desc.components⟩)

/-- The byte width of one value of a numeric run. -/
def storageBytes : StorageType → Nat
  | .packed .i8 => 1 | .packed .i16 => 2
  | .value .i32 | .value .f32 => 4
  | .value .i64 | .value .f64 => 8
  | .value .v128 => 16
  | .value _ => 8

/-- `dataval_byte_length`. -/
def dataBytes (init : List DataElem) : Nat :=
  init.foldl (fun n e => n + match e with
    | .string b => b.length
    | .run t vs => storageBytes t * vs.length
    | .v128 vs => 16 * vs.length) 0

/-- `derive_min_pages`: the pages needed by the active segments with literal offsets. -/
def deriveMinPages (pageSizeLog2 : Option Nat) (segs : List (Option String × List DataElem)) : Nat :=
  let page := 2 ^ pageSizeLog2.getD 16
  let extent := segs.foldl (fun acc (off, init) =>
    match off.bind Elab.Literal.int64? with
    | some o => max acc (o + dataBytes init)
    | none => acc) 0
  max 1 ((extent + page - 1) / page)

/-! ## Literal predicates -/

/-- `Int{32,64}.of_string` at width `bits`: the signed (wrapped) value, if the literal
reads. Decimal literals are range-checked as signed, `0u` decimal and `0x`, `0o`, `0b`
literals as unsigned, then wrapped and negated under a `-`. -/
def ofString? (bits : Nat) (s : String) : Option Int :=
  let (neg, r) := match s.toList with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let wrap (n : Nat) : Int :=
    let v : Int := if neg then -(n : Int) else n
    let m : Int := 2 ^ bits
    let w := v % m
    if w ≥ 2 ^ (bits - 1) then w - m else w
  let unsigned (n : Option Nat) : Option Int :=
    n.bind fun n => if n < 2 ^ bits then some (wrap n) else none
  match r with
  | '0' :: c :: d =>
    if c == 'x' || c == 'X' then unsigned (Elab.Literal.digits 16 d)
    else if c == 'o' || c == 'O' then unsigned (Elab.Literal.digits 8 d)
    else if c == 'b' || c == 'B' then unsigned (Elab.Literal.digits 2 d)
    else if c == 'u' then unsigned (Elab.Literal.digits 10 d)
    else signed neg (Elab.Literal.digits 10 r) bits
  | _ => signed neg (Elab.Literal.digits 10 r) bits
where
  signed (neg : Bool) (n : Option Nat) (bits : Nat) : Option Int :=
    n.bind fun n =>
      if neg then (if n ≤ 2 ^ (bits - 1) then some (-(n : Int)) else none)
      else if n < 2 ^ (bits - 1) then some n else none

/-- `Misc.is_int`: the literal reads at width `bits`, directly or with the `0u` prefix.
A negated hexadecimal literal must not wrap past the minimum. -/
def isInt (bits : Nat) (s : String) : Bool :=
  if s.startsWith "-0x" then
    let r := (s.drop 1).toString
    (ofString? bits r).isSome || (ofString? bits ("0u" ++ r)).isSome
      |> (· && match ofString? bits r with
            | some i => i ≥ 0 || i == -(2 ^ (bits - 1) : Int)
            | none => false)
  else (ofString? bits s).isSome || (ofString? bits ("0u" ++ s)).isSome

/-- `Misc.is_int8` and `Misc.is_int16`: a 32-bit literal whose signed value lies in
`[-2^(w-1), 2^w)`. -/
def isNarrow (w : Nat) (s : String) : Bool :=
  isInt 32 s && match ofString? 32 s with
    | some i => -(2 ^ (w - 1) : Int) ≤ i && i < (2 ^ w : Int)
    | none => false

/-- `Misc.check_float`: `inf`, `nan`, and `nan:0x…` with a payload in `(0, 2^w)` are
accepted by their spelling; any other literal by `finite`. -/
def checkFloat (s : String) (w : Nat) (finite : String → Bool) : Bool :=
  if s.length ≤ 2 then finite s else
  let r := match s.toList with | '+' :: r | '-' :: r => r | r => r
  match r with
  | 'n' :: rest =>
    rest.length == 2 ||
      match ofString? 64 (String.ofList (rest.drop 3)) with
      | some e => e > 0 && e < (2 ^ w : Int)
      | none => false
  | 'i' :: _ => true
  | _ => finite (String.ofList r)

/-- The f64 overflow threshold `2¹⁰²⁴ - 2⁹⁷⁰`: a literal at or above it rounds to
infinity. -/
def f64Limit : Nat := 2 ^ 1024 - 2 ^ 970

/-- A finite literal below the f64 threshold. -/
def finite64 (s : String) : Bool :=
  match Elab.Literal.finiteParts s with
  | none => false
  | some (m, b, e) =>
    if m == 0 then true
    else if e > 1100 then false
    else let (n, d) := Elab.Literal.scaled m b e; n < f64Limit * d

/-- `Misc.is_float32`. -/
def isFloat32 (s : String) : Bool := checkFloat s 23 Elab.Literal.isFloat32

/-- `Misc.is_float64`. -/
def isFloat64 (s : String) : Bool := checkFloat s 52 finite64

/-- `data_run_element_valid`, and the type name a rejection reports. -/
def runValid : StorageType → (String → Bool) × String
  | .packed .i8 => (isNarrow 8, "i8")
  | .packed .i16 => (isNarrow 16, "i16")
  | .value .i32 => (isInt 32, "i32")
  | .value .i64 => (isInt 64, "i64")
  | .value .f32 => (isFloat32, "f32")
  | .value .f64 => (isFloat64, "f64")
  | .value _ => (fun _ => false, "?")

def vecLanes : V128Shape → Nat
  | .i8x16 => 16 | .i16x8 => 8 | .i32x4 | .f32x4 => 4 | .i64x2 | .f64x2 => 2

def vecLane : V128Shape → (String → Bool) × String
  | .i8x16 => (isNarrow 8, "i8") | .i16x8 => (isNarrow 16, "i16")
  | .i32x4 => (isInt 32, "i32") | .i64x2 => (isInt 64, "i64")
  | .f32x4 => (isFloat32, "f32") | .f64x2 => (isFloat64, "f64")

def locPrefix (l : Loc) : String := s!"{l.start}-{l.stop}: "

/-- `type_data_element`. -/
def checkDataElem : DataElem → Except String Unit
  | .string _ => pure ()
  | .run t vs => do
    let (ok, n) := runValid t
    for v in vs do
      unless ok v.desc do
        throw s!"{locPrefix v.loc}This value is out of range for the data run's element type {n}."
  | .v128 vs => do
    for v in vs do
      let k := vecLanes v.desc.shape
      unless v.desc.components.length == k do
        throw s!"{locPrefix v.loc}This v128 lane group must have {k} lanes."
      let (ok, n) := vecLane v.desc.shape
      for c in v.desc.components do
        unless ok c do
          throw s!"{locPrefix v.loc}This value is out of range for the data run's element type {n}."

end Silmaril.Wasm.Wax.Full.Lower
