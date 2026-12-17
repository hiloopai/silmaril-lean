module

public import Silmaril.SSA.LoopConversion.Square.Thms

import Silmaril.Proofs.SSA.LoopConversion.Simulation

/-! Case (c) for SC model trees whose individual actions preserve the footprint. -/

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

open scoped ProdAlg

variable (L : Bridge M sem) (a : Body M s I c) (b : Body M s J d)
  (k : Conversion M s I J m)

include L k in
/-- The immediate-backedge test holds both ways, even for a many-result conversion. -/
theorem silent (hi : I x w) :
    Pool.EquivRet M sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.bind (m x) (fun _ => (⊥ : Tree S.R Y)))) ⊥ (w, SepAlg.emp) :=
  Proofs.silent L k hi

include L a b k

/-- Refinement of the converted loop by the original. Each conversion may have arbitrarily many results. -/
theorem forward
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (m x) d) (Tree.bind (c x) (hat m)))
    (hi : I x w) :
    Below M sem s x w (Tree.bind (m x) (Tree.dagger d)) (Tree.dagger c x) :=
  Proofs.forward L a b k sq hi

/-- For a completed run, choose converted entries from the last round back. -/
theorem backward_exit
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (hi : I x w) (ex : M.Exits (Tree.dagger c x) w ∅ y r) :
    M.Exits (Tree.bind (m x) (Tree.dagger d)) w ∅ y r :=
  Proofs.backward_exit L a b k sq hi ex

/-- With any number of conversion outcomes, the only remaining test is a whole divergent loop from one of them. -/
theorem backward_iff_div
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (hi : I x w) :
    Below M sem s x w (Tree.dagger c x) (Tree.bind (m x) (Tree.dagger d)) ↔
      (M.Diverges (Tree.dagger c x) w → ∃ j t, M.Exits (m x) w ∅ j t ∧ M.Diverges (Tree.dagger d j) t) :=
  Proofs.backward_iff_div L a b k sq hi

/-- Reverse inclusion uses uniqueness of the full conversion outcome at each entry. -/
theorem backward
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (c x) (hat m)) (Tree.bind (m x) d))
    (one : ∀ x w, I x w → M.OneOut (m x) w) (hi : I x w) :
    Below M sem s x w (Tree.dagger c x) (Tree.bind (m x) (Tree.dagger d)) :=
  Proofs.backward L a b k sq one hi

/-- The complete round equation implies the loop equation for a total,
single-outcome conversion on the confined fragment. -/
theorem simulation
    (sq : ∀ x w, I x w → Pool.EquivRet M sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.bind (c x) (hat m))) (Tree.thrF (Tree.bind (m x) d)) (w, emp))
    (one : ∀ x w, I x w → M.OneOut (m x) w) (hi : I x w) :
    Pool.EquivRet M sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.dagger c x)) (Tree.thrF (Tree.bind (m x) (Tree.dagger d))) (w, emp) :=
  ⟨backward L a b k (fun i u hi => (sq i u hi).1) one hi,
    forward L a b k (fun i u hi => (sq i u hi).2) hi⟩

/-- Deterministic original rounds and progress of the converted body suffice
even for nonterminating loops and many-result conversions. Only the forward square is needed. -/
theorem deterministic
    (sq : ∀ x w, I x w → Below M sem s x w (Tree.bind (m x) d) (Tree.bind (c x) (hat m)))
    (one : ∀ x w, I x w → M.OneOut (c x) w) (hi : I x w) :
    Pool.EquivRet M sem (s ∪ supp x ∪ supp w)
      (Tree.thrF (Tree.dagger c x)) (Tree.thrF (Tree.bind (m x) (Tree.dagger d))) (w, emp) :=
  Proofs.deterministic L a b k sq one hi

end SSA.LoopConversion
