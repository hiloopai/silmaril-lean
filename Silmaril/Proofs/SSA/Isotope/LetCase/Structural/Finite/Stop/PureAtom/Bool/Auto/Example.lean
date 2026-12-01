module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Surface

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example.ExampleProofs

open LocallyNameless (AbortEquiv Refinement)
open Reply (Γ₀)
open Native.Example (LeafOp)
open Adaptive.Example (threeAtoms)
open BoolProofs (tree_reflect replay leaf_typed_map symbol_pure)

private def ops1 : Fin 1 → LeafOp := fun _ => .test

private def args1 : (i : Fin 1) → Symbol threeAtoms (instrSrc (τ := Ty Unit) (ops1 i)) :=
  fun _ => .var 1 () rfl

private def idx1 (f : LeafOp) (_ : Symbol threeAtoms (instrSrc (τ := Ty Unit) f)) : Fin 1 := 0

/-- Asking the same query twice is natively asking it once. -/
public theorem twice_equiv_once :
    AbortEquiv false Γ₀ threeAtoms twice.term once.term .unit := by
  have l := replay ops1 args1 idx1 twice ⟨rfl, fun b => ⟨rfl, fun c => by cases c <;> trivial⟩⟩
  have r := replay ops1 args1 idx1 once ⟨rfl, fun b => by cases b <;> trivial⟩
  refine l.trans (Refinement.trans ?_ (LocallyNameless.AbortEquiv.symm r))
  refine tree_reflect (qs := queryTerm ops1 args1)
    (fun i => (queryDerivation ops1 (fun _ => rfl) args1 i).toHasType)
    (fun i => .op (show IsPure (false : Bool) (ops1 i) from rfl) (symbol_pure (args1 i)))
    (leaf_typed_map _) (leaf_typed_map _) (fun σ => ?_)
  simp only [twice, once, AProg.compile, QTree.map, QTree.select, idx1]
  cases σ 0 <;> simp <;>
    first
    | exact Adaptive.Example.sendX.derivation.toHasType
    | exact Adaptive.Example.sendY.derivation.toHasType

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Auto.Example.ExampleProofs
