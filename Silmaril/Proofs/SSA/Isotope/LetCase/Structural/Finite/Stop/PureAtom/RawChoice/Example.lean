module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

/-! # Proofs for the raw choice primitive on erased terms -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample

open EffectExample (EOp)
open LambdaSSA.Semantics.Interaction (Event request term)
open Silmaril.Elgot.ITree (Tree vis)

set_option backward.isDefEq.respectTransparency false

theorem k1_eff : ¬ IsPure (false : Bool) EOp.k1 := fun h => by cases h
theorem k2_eff : ¬ IsPure (false : Bool) EOp.k2 := fun h => by cases h
theorem s_pure : IsPure (false : Bool) EOp.s := rfl

theorem chE_total_proof : ChoiceTotal (false : Bool) chE := by
  intro f hf _ _
  cases f with
  | s => exact ⟨_, rfl⟩
  | k1 => exact absurd hf k1_eff
  | k2 => exact absurd hf k2_eff

noncomputable abbrev prim := choicePrimitive (false : Bool) chE

theorem nest_tree (f g : EOp) (hf : ¬ IsPure (false : Bool) f) (hg : ¬ IsPure (false : Bool) g) :
    term prim env (.op f (.op g (.var 0))) =
      vis (Event.call g x) (fun y => vis (Event.call f y) pure) := by
  simp only [term, env, pure_bind, prim_request_proof hf, prim_request_proof hg, request,
    Silmaril.Elgot.ITree.vis_bind]

theorem nest12_tree_proof : term prim env nest12 = vis (Event.call EOp.k2 x) (fun y => vis (Event.call EOp.k1 y) pure) :=
  nest_tree _ _ k1_eff k2_eff

theorem nest21_tree_proof : term prim env nest21 = vis (Event.call EOp.k1 x) (fun y => vis (Event.call EOp.k2 y) pure) :=
  nest_tree _ _ k2_eff k1_eff

theorem swapped_ne_proof : term prim env nest12 ≠ term prim env nest21 := by
  rw [nest12_tree_proof, nest21_tree_proof]
  refine vis_ne_of_event_ne_proof _ _ fun h => ?_
  injection h with h₁
  cases h₁

theorem s_answer (c : CVal Unit EOp (instrSrc (τ := Ty Unit) EOp.s)) :
    pureAnswer chE EOp.s c = some vs := by
  have hn : ¬ ProdTy (instrTrg (τ := Ty Unit) EOp.s) := fun h => h
  unfold pureAnswer
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
  rfl

theorem test_tree_proof : term prim env test =
    pure (Silmaril.Isotope.Semantics.encodeValue _ (instrTrg (τ := Ty Unit) EOp.s) vs) := by
  have h := prim_of_pureAnswer_proof (pe := (false : Bool)) (ch := chE) s_pure (Code.input 0 : Code EOp) (s_answer _)
  change (pure x >>= prim EOp.s) = _
  rw [pure_bind]
  exact h

theorem test_no_event_proof {R : Type} (e : Event EOp (RAtom Unit EOp) R) (k : R → Tree (Event EOp (RAtom Unit EOp)) _) :
    term prim env test ≠ vis e k := by
  rw [test_tree_proof]
  exact Silmaril.Elgot.ITree.ret_ne_vis _ e k

theorem test_model_proof : (choiceModel (false : Bool) chE).eval EOp.s (Code.input 0 : Code EOp) = pure vs :=
  eval_of_pureAnswer_proof s_pure _ (s_answer _)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample
