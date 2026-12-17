module

public import Silmaril.SSA.LoopConversion.Simulation

import Silmaril.Proofs.SSA.LoopConversion.Finite

/-! Image-finite backward simulation for Krishnaswami’s case (c).
The size of the set may vary from one entry to the next. -/

public section
universe u
namespace SSA.LoopConversion

open Nom SepAlg Machine

variable {A W X Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {M : Machine A S W} {s : Finset A} {I : X → W → Prop} {J : Z → W → Prop}
  {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {x : X} {y : Y} {z : Z} {w v r : W}

variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}

/-- Finitely many nominal outcomes per instruction and no divergence imply finitely many
exits with empty binders. A stable computation has only such exits. -/
theorem finite_exits (steps : ∀ a w O, M.step a w = some O → O.Finite)
    {e : Tree S.R X} (ends : ¬ M.Diverges e w) :
    {p : X × W | M.Exits e w ∅ p.1 p.2}.Finite :=
  Proofs.finite_exits steps ends

/-- The reverse square suffices if each conversion has finitely many pairs of
results and owned states. The two bodies may branch without bound. -/
theorem backward_finite (L : Bridge M sem) (a : Body M s I c) (b : Body M s J d)
    (k : Conversion M s I J m)
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (fin : ∀ x w, I x w → {p : Z × W | M.Exits (m x) w ∅ p.1 p.2}.Finite)
    (hi : I x w) :
    Below M sem s x w (Tree.dagger c x) (Tree.bind (m x) (Tree.dagger d)) :=
  Proofs.backward_finite L a b k sq fin hi

end SSA.LoopConversion
