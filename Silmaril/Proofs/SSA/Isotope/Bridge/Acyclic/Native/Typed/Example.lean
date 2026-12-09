module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Shaped.Thms

/-! # Proofs for the outward ΛSSA regression with a pure product result -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.TypedExample

open LetCase.Structural.Finite.Stop.PureAtom (PureSum SumTy)
open LetCase.Structural.Finite.Stop.PureAtom.ShapedExample (SOp)

theorem pureSum_proof : PureSum (α := Unit) (Φ := SOp) false := by
  intro f hf
  cases f with
  | p => exact ⟨trivial, trivial, trivial⟩
  | k => exact absurd hf (fun h => by cases h)

theorem retest_join_proof :
    ∃ (a : LambdaSSA.Tm SOp) (e : Region SOp) (b : Fin 1 → Region SOp),
      retestE.region = .let₂ a (.cfg e 1 b) :=
  ⟨_, _, _, rfl⟩

theorem retest_validAt_proof : retestE.ValidAt false retestSameE := by
  refine (Code.endpoint_validAt_iff (PureSum.inhabited pureSum_proof) _ _).mpr ?_
  rw [Code.toLetCase_ofLetCase, Code.toLetCase_ofLetCase]
  exact LetCase.Structural.Finite.Stop.PureAtom.ShapedExample.retest_equiv

theorem fwd_not_validAt_proof : ¬ fwdE.ValidAt false fwdAE := by
  intro h
  have e := (Code.endpoint_validAt_iff (PureSum.inhabited pureSum_proof) _ _).mp h
  rw [Code.toLetCase_ofLetCase, Code.toLetCase_ofLetCase] at e
  exact LetCase.Structural.Finite.Stop.PureAtom.ShapedExample.fwd_separates_native e

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.TypedExample
