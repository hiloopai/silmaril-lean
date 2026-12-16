module

public import Silmaril.SSA.PoolTraces.Names.Defs
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Part1.Thms
import Silmaril.Proofs.SSA.PoolTraces.Names

/-! A counterexample to literal infinite trace inclusion for the pool order of
Neel Krishnaswami's *ssa-v2*, concurrent model §5.10. -/

public section

namespace SSA.Pool.PoolTraces.Names

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg
attribute [local instance] partAlg

variable {S : ActSig.{0}} [∀ k, Nominal ℕ (S.Arg k)] [∀ k, Nominal ℕ (S.Ret k)]
  {W : Type} [NomSepAlg ℕ W] {M : Machine ℕ S W}

/-- The environment creating locks of arbitrary fresh names is admissible. -/
theorem start : Start (supply W false) {0} Tbl.nil 0 emp none .start :=
  Proofs.start

omit [∀ k, Nominal ℕ (S.Arg k)] [∀ k, Nominal ℕ (S.Ret k)] in
/-- Both programs fit the initial empty environment part. -/
theorem initialFit (c : Tree (thrSigF ℕ PUnit S).R PUnit) :
    FitsAt (emptyPred W) (Cfg.one Tbl.nil 0 c emp none) emp emp :=
  Proofs.initialFit c

/-- Each move of the single prescribed sequence occurs in the named environment. -/
theorem admissible {q q' B N l b} (h : Link W true q B N l b q') :
    Link W false q B N l b q' :=
  Proofs.admissible h

/-- The fixed sequence has no choice of move at any position. -/
theorem unique {q q' q'' B N l b B' N' l' b'}
    (h : Link W true q B N l b q') (h' : Link W true q B' N' l' b' q'') :
    B = B' ∧ N = N' ∧ l = l' ∧ b = b' ∧ q' = q'' :=
  Proofs.unique h h'

/-- Fixing the spellings of all future atoms violates equivariance. -/
theorem not_named : ¬ (supply W true).Named {0} :=
  Proofs.not_named

/-- Krishnaswami's lock creation and destruction law identifies the two programs. -/
theorem equivalent (hw : NomSepAlg.W1 ℕ W) (he : M.Equivariant) :
    Pool.Equiv M (emptyPred W) {0} (reserve S) (plain S) emp :=
  Proofs.equivalent hw he

omit [∀ k, Nominal ℕ (S.Arg k)] in
/-- After a plain return the environment can use every positive atom in order. -/
theorem plain_covers :
    Infs M (emptyPred W) (supply W true) {0} (Cfg.one Tbl.nil 0 (plain S) emp none) .start :=
  Proofs.plain_covers

omit [∀ k, Nominal ℕ (S.Arg k)] in
/-- A privately allocated atom remains known after destruction and blocks the sequence. -/
theorem reserve_fails :
    ¬ Infs M (emptyPred W) (supply W true) {0} (Cfg.one Tbl.nil 0 (reserve S) emp none) .start :=
  Proofs.reserve_fails

/-- The separation holds on Krishnaswami's heap machine without any assumptions. -/
theorem heap_counterexample :
    Pool.Equiv (heapMachine ℕ) (emptyPred (Heap ℕ)) {0} (reserve (heapSig ℕ)) (plain (heapSig ℕ)) emp ∧
    Infs (heapMachine ℕ) (emptyPred (Heap ℕ)) (supply (Heap ℕ) true) {0}
      (Cfg.one Tbl.nil 0 (plain (heapSig ℕ)) emp none) .start ∧
    ¬ Infs (heapMachine ℕ) (emptyPred (Heap ℕ)) (supply (Heap ℕ) true) {0}
      (Cfg.one Tbl.nil 0 (reserve (heapSig ℕ)) emp none) .start :=
  ⟨equivalent Heap.w1 heap_equivariant, plain_covers, reserve_fails⟩

end SSA.Pool.PoolTraces.Names
