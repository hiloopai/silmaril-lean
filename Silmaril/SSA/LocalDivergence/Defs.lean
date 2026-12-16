module

public import Silmaril.SSA.Krishnaswami.Thread.PoolNomBeside.Thms

/-!
# Autonomous runs in Neel Krishnaswami's concurrent SSA

New definitions for the suffix of a `DivAt` witness after its last
environment move. The pool retains all its threads, resources and table.
-/

@[expose] public section
namespace SSA.LocalDivergence
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  (M : Machine A S W) (sem : F → Set (Part A W F))

/-- The frame may be chosen afresh at each step. The names of the
frame must already be known, and it must fit the pool before the step. -/
def autonomous : Sys (Finset A × Cfg A S W F X) where
  step s s' := ∃ g t B N, supp g ⊆ s.1 ∧ Fits sem s.2 g ∧
    Step M sem s.2 g t B N s'.2 ∧ Disjoint B s.1 ∧ s'.1 = s.1 ∪ N
  move _ _ _ := False
  bot s := s.2.AtBot

end SSA.LocalDivergence
