module

import Silmaril.Formats.VegaLite.Json.Defs

/-! # VegaLite JSON encoding structural properties

Properties of the structural JSON encoding, ensuring the encoder
produces well-formed JSON ASTs matching the Vega-Lite v5 schema
conventions.
-/

namespace Silmaril.Formats.VegaLite.Json

/-- Every mark type has a non-empty string encoding. -/
theorem encodeMark_nonempty (m : Mark) : (encodeMark m).length > 0 := by
  cases m <;> decide

/-- Every measurement type has a non-empty string encoding. -/
theorem encodeMType_nonempty (t : MType) : (encodeMType t).length > 0 := by
  cases t <;> decide

/-- Every aggregate op has a non-empty string encoding. -/
theorem encodeAggregateOp_nonempty (op : AggregateOp) :
    (encodeAggregateOp op).length > 0 := by
  cases op <;> decide

/-- Mark encoding is injective (distinct marks → distinct strings). -/
theorem encodeMark_injective (m1 m2 : Mark) (h : encodeMark m1 = encodeMark m2) :
    m1 = m2 := by
  cases m1 <;> cases m2 <;> first | rfl | simp [encodeMark] at h

/-- MType encoding is injective. -/
theorem encodeMType_injective (t1 t2 : MType) (h : encodeMType t1 = encodeMType t2) :
    t1 = t2 := by
  cases t1 <;> cases t2 <;> first | rfl | simp [encodeMType] at h

end Silmaril.Formats.VegaLite.Json
