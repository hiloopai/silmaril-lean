module

public import Silmaril.SSA.HeapAccessible.Computations.Thms
public import Silmaril.SSA.HeapAccessible.Presentable.Thms
public import Mathlib.CategoryTheory.Presentable.Finite

/-! # Accessibility of Neel Krishnaswami's local heap monads

New proofs answering the open question in *A commutative state monad
over heaps*, `notes/heap-monad.md` §6, `ssa-v2` revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
open HeapLocal
variable (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] (b : Bool)

/-- Both local monads preserve all small filtered colimits. -/
theorem preservesFiltered : PreservesFilteredColimitsOfSize.{0, 0} (monadOver A H b).toFunctor :=
  ⟨fun _ _ _ => ⟨fun {F} => preservesColimit F b⟩⟩

/-- The accessibility bound is ℵ₀, independent of the size of the nominal heap. -/
theorem finitary : (monadOver A H b).toFunctor.IsFinitelyAccessible.{0} :=
  Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr (preservesFiltered A H b)

theorem accessible : (monadOver A H b).toFunctor.IsAccessible.{0} :=
  ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, finitary A H b⟩

theorem accessibleAt (κ : Cardinal.{0}) [Fact κ.IsRegular] :
    (monadOver A H b).toFunctor.IsCardinalAccessible κ :=
  ⟨fun J _ _ => let _ := isFiltered_of_isCardinalFiltered J κ
    ⟨fun {F} => preservesColimit F b⟩⟩

end Silmaril.SSA.HeapAccessible
