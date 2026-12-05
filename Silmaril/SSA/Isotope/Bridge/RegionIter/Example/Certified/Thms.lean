module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Certified.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Example.Certified

/-! # The nested region with a cross-level back edge is a direct exit, natively

`nested` (an outer CFG whose block body is an inner CFG; the inner block jumps
back to the outer block) runs `B(inl ())`, `I(())`, `B(inr ())`, then exits `0`
with `()`.

- `nested_cert`: a native LetIter equation from the compiled program
  `encodeRegion nested` to the packed exit `inl ()`. It uses two outer and one
  inner `fixpoint` unfoldings and case/let reductions, along that run.
- `nested_iterAbortEquiv`: the compiled programs of `nested` and of
  `direct = br 0 ()` are LetIter abort-equivalent.
- `nested_regionValidity`: hence, by
  `encodeRegion_regionValidity_iff_iterAbortEquiv`, the two original native
  regions have equal `denoteRegion` in every repaired-class model over `Ty α`.
  No `PureInhabited` hypothesis is needed.
-/

public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

open SSA.FiniteSum (sumTy)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)

theorem direct_typed : LambdaSSA.Region.HasType ([] : List (Ty α)) (direct Φ) (List.ofFn (exitT α)) :=
  .br rfl .unit

theorem direct_scoped : (direct Φ).Scoped 1 0 := by
  simp [direct, LambdaSSA.Region.Scoped, LambdaSSA.Tm.Scoped]

theorem encodeRegion_direct : encodeRegion (direct Φ) direct_scoped = .inl .unit := rfl

theorem nested_cert :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) .nil
      (encodeRegion (nested Φ) nested_scoped) (.inl .unit) (sumTy (exitT α)) :=
  Cert.cert pe

theorem nested_iterAbortEquiv :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) .nil
      (encodeRegion (nested Φ) nested_scoped) (encodeRegion (direct Φ) direct_scoped) (sumTy (exitT α)) :=
  .equiv (nested_cert pe)

/-- The nested cyclic region and the direct exit are the same native region in
every repaired-class model over free type codes. -/
theorem nested_regionValidity :
    RepairedRegionValidity pe (nested_typed (α := α) (Φ := Φ)) (direct_typed (α := α) (Φ := Φ)) :=
  (encodeRegion_regionValidity_iff_iterAbortEquiv pe nested_scoped direct_scoped _ _).2
    (nested_iterAbortEquiv pe)

end Silmaril.Isotope.Morphism.SSAIter.Example
