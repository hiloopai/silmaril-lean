module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.CoreSuper.Thms

/-! # Core supertype matching: tests

Each pair is decided by the production `coreSuperOk` (kernel-evaluated) and turned into, or
refuted as, `CoreSuperOk` by `coreSuperOk_iff`. The types use abstract heap types only, so
the empty environment suffices. -/

namespace Silmaril.Wasm.Wax.Full.Validate.CoreSuperTests

open Target

def E : TypeEnv := {}

def anyR : BValType := .ref ⟨true, .any⟩
def eqR : BValType := .ref ⟨true, .eq⟩

def fn (ps rs : List BValType) : BSubType :=
  { typ := .func ⟨(ps.map fun t => (none, t)).toArray, rs.toArray⟩, supertype := none, final := false }

def st (fs : List BFieldType) : BSubType :=
  { typ := .struct (fs.map fun f => (none, f)).toArray, supertype := none, final := false }

def ar (f : BFieldType) : BSubType := { typ := .array f, supertype := none, final := false }

def fld (m : Bool) (t : BStorageType) : BFieldType := ⟨m, t⟩

/-- Contravariant parameters, covariant results: `(anyref) → eqref` matches `(eqref) → anyref`. -/
theorem func_ok : CoreSuperOk E (fn [anyR] [eqR]) (fn [eqR] [anyR]) :=
  coreSuperOk_iff.mp (by decide +kernel)

/-- The reverse does not: a parameter may only widen. -/
theorem func_rev : ¬ CoreSuperOk E (fn [eqR] [anyR]) (fn [anyR] [eqR]) := fun h => by
  have := coreSuperOk_iff.mpr h; revert this; decide +kernel

/-- Arities must agree. -/
theorem func_arity : ¬ CoreSuperOk E (fn [anyR] []) (fn [] []) := fun h => by
  have := coreSuperOk_iff.mpr h; revert this; decide +kernel

/-- Width: a struct may add fields after its supertype's. -/
theorem struct_width : CoreSuperOk E (st [fld false (.value .i32), fld false (.value .i64)])
    (st [fld false (.value .i32)]) :=
  coreSuperOk_iff.mp (by decide +kernel)

/-- It may not drop any. -/
theorem struct_narrow : ¬ CoreSuperOk E (st [fld false (.value .i32)])
    (st [fld false (.value .i32), fld false (.value .i64)]) := fun h => by
  have := coreSuperOk_iff.mpr h; revert this; decide +kernel

/-- Depth: an immutable field is covariant ... -/
theorem field_cov : CoreSuperOk E (ar (fld false (.value eqR))) (ar (fld false (.value anyR))) :=
  coreSuperOk_iff.mp (by decide +kernel)

/-- ... a mutable one invariant ... -/
theorem field_mut : ¬ CoreSuperOk E (ar (fld true (.value eqR))) (ar (fld true (.value anyR))) :=
  fun h => by have := coreSuperOk_iff.mpr h; revert this; decide +kernel

/-- ... and mutability itself must agree. -/
theorem field_mutability : ¬ CoreSuperOk E (ar (fld false (.value eqR))) (ar (fld true (.value eqR))) :=
  fun h => by have := coreSuperOk_iff.mpr h; revert this; decide +kernel

/-- Packed storage types are compared exactly. -/
theorem packed_ne : ¬ CoreSuperOk E (ar (fld false (.packed .i8))) (ar (fld false (.packed .i16))) :=
  fun h => by have := coreSuperOk_iff.mpr h; revert this; decide +kernel

/-- Different composite kinds never match. -/
theorem kind_ne : ¬ CoreSuperOk E (st []) (ar (fld false (.value .i32))) :=
  fun h => by have := coreSuperOk_iff.mpr h; revert this; decide +kernel

/-- The declarative side alone, without the checker: the rejection of `field_mut` is the
contravariance half of `FieldSubOk`. -/
example (h : FieldSubOk E (fld true (.value eqR)) (fld true (.value anyR))) :
    E.valSub anyR eqR = true := (h.2).2 rfl

end Silmaril.Wasm.Wax.Full.Validate.CoreSuperTests
