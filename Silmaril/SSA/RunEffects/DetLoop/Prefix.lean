module

public import Silmaril.SSA.PoolTraces.History.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong.Thms
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Prefix

/-!
Krishnaswami's finite-cut theorem allows arbitrary environments, including
one tagged with a finite word. This yields its literal-history version
without any action of permutations on the tags.
-/

public section

namespace SSA.RunEffects.DetLoop

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F W X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F Y}
  {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {x : X}

open Pool.PoolTraces.History

/-- Every finite history of the loop occurs literally at some cutoff with
any prescribed tail. Completed pools are preserved exactly. -/
theorem cut_word (d : X → Tree (thrSigF A F S).R Y) {w : List (Event E)}
    {K : Finset A} {σ : Cfg A S W F Y} {r : E.Q}
    (path : Along M sem E w (D, Cfg.one T t (Tree.dagger c x) p o, q) (K, σ, r)) :
    ∃ n τ, Along M sem E w (D, Cfg.one T t (Tree.cutOff c d n x) p o, q) (K, τ, r) ∧
      (σ.pool.dom = ∅ → τ = σ) :=
  Proofs.cut_word d path

end SSA.RunEffects.DetLoop
