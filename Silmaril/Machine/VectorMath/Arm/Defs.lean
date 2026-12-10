module

public import Silmaril.Machine.VectorMath.Element.Defs
public import Silmaril.Numeric.Vec.Defs

/-! # AArch64 integer vector values and logical predicates -/

@[expose] public section
namespace Silmaril.Machine.VectorMath

namespace Neon

/-- AdvSIMD Q vectors. D vectors and scalar forms are outside this profile. -/
def lanes (e : Element) := 128 / e.bits
abbrev Data (e : Element) := Numeric.Vec (BitVec e.bits) (lanes e)

def add {e : Element} (x y : Data e) : Data e := Numeric.Vec.zipWith (· + ·) x y

/-- CMEQ returns a whole lane of ones for true. -/
def cmeq {e : Element} (x y : Data e) : Data e :=
  fun i => if x i = y i then BitVec.allOnes e.bits else 0

end Neon

namespace Sve

/-- Non-streaming SVE vector length in multiples of 128 bits, from 1 through 16. -/
structure Shape where
  quads : Nat
  valid : 1 ≤ quads ∧ quads ≤ 16
  element : Element

def Shape.bits (s : Shape) := 128 * s.quads
def Shape.lanes (s : Shape) := s.bits / s.element.bits
abbrev Data (s : Shape) := Numeric.Vec (BitVec s.element.bits) s.lanes
/-- One predicate value per logical element, already projected at this granularity. -/
abbrev Pred (s : Shape) := Numeric.Vec.Mask s.lanes

/-- Supply the first operand for ACLE merging, all zeros for zeroing.
For don't-care results only enabled lanes are specified. -/
def select {s : Shape} (pg : Pred s) (on off : Data s) : Data s :=
  Numeric.Vec.select pg on off

def add {s : Shape} (pg : Pred s) (off x y : Data s) : Data s :=
  select pg (Numeric.Vec.zipWith (· + ·) x y) off

/-- SVE comparisons clear inactive predicate elements. -/
def cmpeq {s : Shape} (pg : Pred s) (x y : Data s) : Pred s :=
  fun i => pg i && (x i == y i)

end Sve
end Silmaril.Machine.VectorMath
