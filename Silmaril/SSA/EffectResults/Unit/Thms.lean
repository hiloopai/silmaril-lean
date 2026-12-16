module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitOut.Thms
import Silmaril.Proofs.SSA.EffectResults.Unit

/-!
# A singleton outcome for a deterministic unit of threads

New Silmaril proofs for Neel Krishnaswami's *ssa-v2*, concurrent T5.
See `NOTICES/KrishnaswamiSSA`. The source unit predicates and
`Pool.DetU.out_eq` agree at `9ba67f0` and `97309f8`.
-/

public section

universe u
namespace SSA.EffectResults.Unit

open Nom SepAlg Machine
open scoped ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X F : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {M : Machine A S W} {D : Finset A} {h g w : W}

/-- Scheduling the embedding of a supported tree with exactly one outcome
preserves that property. No restriction on its number of steps. -/
theorem solo_one (hE : M.Equivariant) (hI : M.NoInvent)
    {b : Tree S.R X} (hs : Supports (↑D : Set A) b) (hd : M.OneOut b w) :
    M.withSched.OneOut (run (St.init (Tree.forget (Tree.thrF b : Tree (thrSigF A F S).R X)))) w :=
  Proofs.solo_one hE hI hs hd

/-- With the same hypotheses as `Pool.DetU.out_eq`, the scheduler has
exactly one recorded outcome. It can be divergence. The unit itself
may contain thread nodes. No persistence premise is needed. -/
theorem det_one [Nonempty F] {sem : F → Set (Part A W F)} {c : Tree (thrSigF A F S).R X}
    (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hd : Pool.DetU M sem (fun _ => ∅) D c ((h, emp) : Part A W F))
    (hh : supp h ⊆ D) (hg : supp g ⊆ D) (hj : Join h g w) :
    ∃ o, M.withSched.out (run (St.init (Tree.forget c))) w = some {o} :=
  Proofs.det_one hE hI hW hd hh hg hj

end SSA.EffectResults.Unit
