module

public import Silmaril.Dwarf.Info.Framing.Defs

/-! # Indexed little-endian bytes for DWARF framing certificates -/

@[expose] public section
namespace Silmaril.Dwarf.Info.Packed

/-- A total byte accessor with a separate logical length. No successful frame extends
past that length. Bytes outside it are immaterial. -/
structure View where
  size : Nat
  byte : Nat → UInt8

/-- Each page is a natural number holding 32 bytes, least significant
byte first. Only the low 256 bits contribute. The last page may be short. -/
def View.pages (size : Nat) (page : Nat → Nat) : View :=
  ⟨size, fun i => UInt8.ofNat (page (i / 32) >>> (8 * (i % 32)))⟩

/-- Read an existing array directly at runtime. -/
def View.ofBytes (data : ByteArray) : View :=
  ⟨data.size, fun i => data.data[i]?.getD 0⟩

/-- Logical image. Proofs need not expand this array. -/
def View.image (v : View) : ByteArray :=
  ⟨Array.ofFn fun i : Fin v.size => v.byte i.val⟩

/-- Bind a view to an independently supplied byte array. -/
def View.Agrees (v : View) (data : ByteArray) : Prop :=
  data.size = v.size ∧ ∀ i, i < v.size → data.data[i]? = some (v.byte i)

/-- Materialize only a bounded field. -/
def View.digits (v : View) (pos : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => v.byte pos :: v.digits (pos + 1) n

def View.uint (v : View) (pos width : Nat) : Nat :=
  Wire.decode .little (v.digits pos width)

/-- Use the released LEB digit model, with positions instead of array cursors. -/
def View.leb (v : View) (stop : Nat) : Nat → Nat → Option (Wire.Leb × Nat)
  | 0, _ => none
  | fuel + 1, pos =>
    if pos < stop then
      let b := (v.byte pos).toNat
      if lo : b < 128 then some (.last ⟨b, lo⟩, pos + 1)
      else (v.leb stop fuel (pos + 1)).map fun (ds, j) => (.more ⟨b % 128, by omega⟩ ds, j)
    else none

def View.uleb (v : View) (stop pos : Nat) : Option (Nat × Nat) := do
  let (ds, j) ← v.leb stop 10 pos
  if ds.unsigned < 2 ^ 64 then some (ds.unsigned, j) else none

def View.slebEnd (v : View) (stop pos : Nat) : Option Nat := do
  let (ds, j) ← v.leb stop 10 pos
  if -(2 ^ 63) ≤ ds.signed ∧ ds.signed < 2 ^ 63 then some j else none

/-- Locate the terminator without retaining the string. -/
def View.stringEnd (v : View) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, pos => if v.byte pos = 0 then some (pos + 1) else v.stringEnd n (pos + 1)

/-- Compare a bounded segment of a supplied logical section. Several
independently checked segments can establish whole-section agreement. -/
def View.check (v : View) (data : ByteArray) (pos n : Nat) : Bool :=
  pos + n ≤ v.size && pos + n ≤ data.size &&
    (List.range n).all (fun k => data.data[pos + k]? == some (v.byte (pos + k)))

end Silmaril.Dwarf.Info.Packed
