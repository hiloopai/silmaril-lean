module

public import Silmaril.SSA.HeapLocal.Power.Defs

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  (Y Z : Alg A H b) {U V : Family A H}

private theorem test_natural (f : Hom V (wand Y.A Z.A)) (k : Arr b U Y.A) :
    f.comp (test Y Z k) = curry (pull Z (ctx V k) (uncurry f)) := by
  have e := pull_interchange Z (ret b f) k (ev Y.A Z.A)
  rw [rctx_ret, rctx_ret, pull_ret, pull_ret] at e
  exact ((separation A H).curry_natural f _).symm.trans (congrArg curry e.symm)

theorem sections_iff (f : Hom U (wand Y.A Z.A)) :
    (∀ u, linearSections Y Z (f u)) ↔ LinearRight U Y Z (uncurry f) := by
  rw [right_iff]
  let k := ret b (act Y)
  let j := Hom.id (T b Y.A)
  have e : (∀ u, linearSections Y Z (f u)) ↔ f.comp (test Y Z k) = f.comp (test Y Z j) :=
    ⟨fun h => Hom.ext h, fun h u => app_eq h u⟩
  rw [e, test_natural, test_natural]
  exact ⟨fun h => congrArg uncurry h, congrArg curry⟩

theorem applyHom_injective : Function.Injective (applyHom (U := U) Y Z) := by
  intro f g h
  rw [← uncurry_include, ← uncurry_include] at h
  have e := congrArg curry h
  change (separation A H).curry ((separation A H).uncurry _) =
    (separation A H).curry ((separation A H).uncurry _) at e
  rw [Split.curry_uncurry, Split.curry_uncurry] at e
  exact Hom.ext fun x => Subtype.ext (app_eq e x)

end Silmaril.SSA.HeapLocal.Algebra.Proofs
