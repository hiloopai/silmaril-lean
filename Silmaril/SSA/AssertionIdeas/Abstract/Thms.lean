module

public import Silmaril.SSA.AssertionIdeas.Abstract.Defs
import Silmaril.Proofs.SSA.AssertionIdeas.Abstract.Thms

/-! # Abstract completeness over a fixed pure and assertion theory (§6.5) -/

public section
namespace Silmaril.SSA.AssertionIdeas.Abstract

open Silmaril.SSA.AssertionIdeas.Abstract
open CategoryTheory MonoidalCategory CartesianMonoidalCategory _root_.SSA

universe u v w z
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Tests.{u,v,w} V} {Op : V → V → Type w} {T : Theory G Op}
  {Δ A : V} {f g : Code G Op Δ A}

theorem sound (M : Model.{u,v,w,z} G Op) (ok : Models M T) (h : Der T f g) :
    eval M f = eval M g :=
  Proofs.SSA.AssertionIdeas.Abstract.sound M ok h

/-- The separating model has no extra computations. Every element is
denoted by a tree, and two trees coincide precisely when derivable. -/
theorem term_model (T : Theory G Op) :
    ∃ M : Model.{u,v,w,max u v w} G Op, Models M T ∧
      (∀ (Δ A : V) (c : M.K.Hom Δ A), ∃ t, eval M t = c) ∧
      ∀ (Δ A : V) (f g : Code G Op Δ A), eval M f = eval M g ↔ Der T f g :=
  Proofs.SSA.AssertionIdeas.Abstract.term_model T

/-- Target A. Soundness also holds for hom sets of any other size. -/
theorem targetA : Der T f g ↔
    ∀ M : Model.{u,v,w,max u v w} G Op, Models M T → eval M f = eval M g :=
  Proofs.SSA.AssertionIdeas.Abstract.targetA

end Silmaril.SSA.AssertionIdeas.Abstract
