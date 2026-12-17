module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Finite.Thms
public import Silmaril.SSA.Refinement.DeterministicPools.Thms
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Exit

/-! Independent proof for Neel Krishnaswami's SC order on runs.
A cutoff with no reachable bottom simulates the unbounded loop step for step. -/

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

/-- Absence of a reachable bottom thread suffices for the five-clause
comparison, even if the cutoff takes infinitely many pool steps. -/
theorem below_cut_of_no_bot (n : ℕ)
    (nb : ∀ {v}, (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o, q) v →
      ¬ v.2.1.AtBot) :
    PoolLeR M sem E D (Cfg.one T t (Tree.dagger c x) p o)
      (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o) q :=
  Proofs.below_cut_of_no_bot n nb

/-- If no finite observer prefix of the cutoff permits autonomous divergence,
all five observations of the loop are observations of that cutoff. -/
theorem below_cut (n : ℕ)
    (hn : ∀ r, ¬ DivAt M sem E D (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o) q r) :
    PoolLeR M sem E D (Cfg.one T t (Tree.dagger c x) p o)
      (Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n x) p o) q :=
  Proofs.below_cut n hn

variable [∀ k, Nominal A (S.Arg k)] [Nominal A Y] {b : Tree S.R Y}

/-- One exit of a persistent, single-outcome bound of one cutoff makes that
same tree a bound of the valid loop. The exit need only exist on the owned state. -/
theorem below_of_exit (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    {n : ℕ} (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (bound : LeRet M sem D (Tree.cutOff c (fun _ => ⊥) n x) b.thrF p)
    (one : M.OneOut b p.1) {B : Finset A} {y : Y} {w : W} (exit : M.Exits b p.1 B y w) :
    LeRet M sem D (Tree.dagger c x) b.thrF p :=
  Proofs.below_of_exit hw hp valid bound one exit

end SSA.RunEffects.DetLoop
