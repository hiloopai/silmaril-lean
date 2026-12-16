module

public import Silmaril.Dwarf.Wire.Defs

/-! # Checked DWARF 4/5 field writers (§§7.2, 7.4 and 7.6) -/

@[expose] public section
namespace Silmaril.Dwarf.Wire.Writer

inductive Failure where
  | overflow | unsupportedWidth | wrongSection | embeddedZero
  deriving DecidableEq, Repr

abbrev Output := Except Failure (List UInt8)

/-- Write exactly n bytes. The raw field of width zero can only encode zero. -/
def uint (e : Endian) (n v : Nat) : Output :=
  if v < 256 ^ n then .ok (encode e n v) else .error .overflow

def address (e : Endian) (n v : Nat) : Output :=
  if n ∈ [1, 2, 4, 8] then uint e n v else .error .unsupportedWidth

/-- The target is implied by the surrounding form. Check the tag before erasing it. -/
def offset (e : Endian) (f : Format) (target : Section) (off : Offset) : Output :=
  if off.sectionId = target then uint e f.offsetSize off.value else .error .wrongSection

def uleb (v : Nat) : Output :=
  if v < 2 ^ 64 then .ok (unsignedDigits 9 v).bytes else .error .overflow

def sleb (v : Int) : Output :=
  if -(2 ^ 63) ≤ v ∧ v < 2 ^ 63 then .ok (signedDigits 9 v).bytes else .error .overflow

def zbytes (bs : List UInt8) : Output :=
  if 0 ∈ bs then .error .embeddedZero else .ok (bs ++ [0])

/-- Reject reserved 32-bit lengths. Never promote a caller's format implicitly. -/
def initialLength (e : Endian) (f : Format) (n : Nat) : Output :=
  if n < f.lengthBound then .ok (lengthBytes e f n) else .error .overflow

def contribution (e : Endian) (f : Format) (payload : List UInt8) : Output :=
  (initialLength e f payload.length).map (· ++ payload)

/-- Prefix correctness at any offset in any bounded cursor, even inside a nested table. -/
def ReadsBack {α : Type} (r : Reader α) (v : α) (bs : List UInt8) : Prop :=
  ∀ c tail, c.bytes = bs ++ tail →
    ∃ rest, r c = .ok (v, rest) ∧ Advanced c rest bs.length ∧ rest.bytes = tail

end Silmaril.Dwarf.Wire.Writer
end
