module

public import Silmaril.Formats.Json.RawPath.Defs
public import Silmaril.Formats.Json.Ordered

import Silmaril.Proofs.Formats.Json.RawPath.Lookup

public section

namespace Silmaril.Formats.RawJsonPath

universe u v w x

variable {Key : Type v} {Scalar : Type u} [BEq Key]
  {root target : KeyedRawJson Key Scalar} {steps : KeyedJsonPath Key}

/-- Successful lookup with an encoded key selects the sole matching edge. -/
theorem resolveStepBy_eq_ok_some_iff {Name : Type w} {Error : Type x}
    (encodeKey : Name → Key) (duplicateKey : Name → Error) {step : KeyedJsonStep Name} :
    resolveStepBy encodeKey duplicateKey root step = .ok (some target) ↔
      StepReaches root (mapStep encodeKey step) target :=
  Proofs.Formats.Json.RawPath.resolveStepBy_eq_ok_some_iff encodeKey duplicateKey

theorem resolve_eq_ok_some_iff :
    resolve root steps = .ok (some target) ↔ Reaches root steps target :=
  Proofs.Formats.Json.RawPath.resolve_eq_ok_some_iff

theorem get?_eq_some_iff : get? root steps = some target ↔ Reaches root steps target :=
  Proofs.Formats.Json.RawPath.get?_eq_some_iff

/-- Every caller fallback yields the selected subtree on a successful path. -/
theorem getD_eq_ok_of_reaches (h : Reaches root steps target)
    (fallback : KeyedRawJson Key Scalar) : getD root steps fallback = .ok target := by
  simp [getD, resolve_eq_ok_some_iff.mpr h, Except.map]

/-- When every object in the root has distinct keys, checked lookup agrees with
the raw first-match lookup, including on missing paths. -/
theorem resolve_eq_ok_get?_of_wellFormed {K : Type} [BEq K] [LawfulBEq K]
    {root : KeyedRawJson K Scalar} (h : root.WellFormed) (steps : KeyedJsonPath K) :
    resolve root steps = .ok (root.get? steps) :=
  Proofs.Formats.Json.RawPath.resolve_eq_ok_get?_of_wellFormed h steps

end Silmaril.Formats.RawJsonPath
