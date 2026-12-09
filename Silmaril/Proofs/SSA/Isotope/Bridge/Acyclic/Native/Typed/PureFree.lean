module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.PureFree.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Thms

/-! # Proofs for the pure-free outward ΛSSA pair at an `empty` input -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureFreeExample

open LetCase.LocallyNameless (AbortEquiv HasType)
open LetCase.Structural.Reply (Γ₀)
open scoped LetCase.Structural.Finite

theorem none_pure_proof : ∀ f : VOp, ¬ IsPure (false : Bool) f := fun f h => by cases f; cases h

theorem twice_join_proof :
    ∃ (e : Region VOp) (b : Fin 1 → Region VOp), twiceE.region = .cfg e 1 b :=
  ⟨_, _, rfl⟩

theorem abortEquiv_proof : AbortEquiv (false : Bool) Γ₀ emptyIn onceTm twiceTm .unit :=
  LetCase.Structural.Finite.Stop.PureAtom.Mixed.shape_ext_at (pe := (false : Bool)) .empty
    dOnce.toHasType dTwice.toHasType (fun s => nomatch s)

theorem valid_proof : onceE.Valid twiceE := by
  refine (Code.endpoint_valid_iff none_pure_proof _ _).mpr ?_
  rw [Code.toLetCase_ofLetCase, Code.toLetCase_ofLetCase]
  exact abortEquiv_proof

theorem structural_slots : {n : Nat} → {γ : LetCase.Structural.Finite.Context n} →
    LetCase.Structural.Finite.StructuralContext γ → ∀ i, ∃ s : LetCase.Structural.Finite.Shape, γ.get i = s.ty
  | _, _, .nil, i => i.elim0
  | _, _, .snoc h s, i => Fin.cases ⟨s, rfl⟩ (fun j => structural_slots h j) i

theorem not_structural_proof : ¬ LetCase.Structural.Finite.StructuralContext emptyIn := by
  intro h
  obtain ⟨s, hs⟩ := structural_slots h 0
  cases s <;> cases hs

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.PureFreeExample
