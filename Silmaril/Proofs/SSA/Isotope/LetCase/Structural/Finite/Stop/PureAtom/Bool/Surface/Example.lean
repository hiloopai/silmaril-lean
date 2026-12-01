module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example.ExampleProofs

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open Adaptive.Example (threeAtoms ops args)

public theorem switching_covered : switching.Covered ops args idx Fin.elim0 := by
  refine ⟨rfl, fun b => ⟨?_, fun c => ?_⟩⟩
  · cases b <;> rfl
  · cases c
    · exact ⟨rfl, fun d => by cases d <;> trivial⟩
    · trivial

public theorem staged_covered : staged.Covered ops args idx Fin.elim0 := by
  refine ⟨rfl, fun b => ?_⟩
  cases b
  · refine ⟨rfl, fun c => ?_⟩
    cases c
    · exact ⟨rfl, fun d => by cases d <;> trivial⟩
    · trivial
  · exact ⟨rfl, fun c => by cases c <;> trivial⟩

/-- The compiler interns the repeated key `test x` to one index. -/
public theorem switching_compile :
    switching.compile idx Fin.elim0 = Adaptive.Example.cofactored := rfl

public theorem staged_compile : staged.compile idx Fin.elim0 = Adaptive.Example.merged := rfl

/-- The two surface programs are natively equal, through the generic replay. -/
public theorem switching_equiv_staged :
    AbortEquiv false Γ₀ threeAtoms switching.term staged.term .unit := by
  have l := BoolProofs.replay ops args idx switching switching_covered
  have r := BoolProofs.replay ops args idx staged staged_covered
  rw [switching_compile] at l
  rw [staged_compile] at r
  exact l.trans (Adaptive.Example.shared_key.trans (LocallyNameless.AbortEquiv.symm r))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface.Example.ExampleProofs
