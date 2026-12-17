module

public import Silmaril.SSA.DeterministicThrough.Defs
public import Silmaril.SSA.Refinement.DeterministicPools.Through.Thms
import Silmaril.Proofs.SSA.DeterministicThrough.Base

/-! The base case of Neel Krishnaswami's §7.14 (T1), for both predicates. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg Refinement
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable (hi : M.NoInvent) {b : Tree S.R X}

include hw he hs hi

/-- Only the terminating branch needs progress. A single outcome on the owned world
and persistence along the tree suffice when an exit implies totality on runs. -/
theorem through_of_exit_total (acts : Machine.Acts M.PersAct b)
    (hb : Supports (↑D : Set A) b) (one : M.OneOut b p.1)
    (progress : ∀ K, D ⊆ K → (∃ B x w, M.Exits b p.1 B x w) →
      NoFault.RunTotal M sem Set.univ (fun _ => ∅) K b.thrF p) :
    DetThru M sem D b.thrF p ∧ DetThruDone M sem D b.thrF p :=
  DeterministicThroughProofs.through_of_exit_total hw he hs hi acts hb one progress

/-- §7.14 (T1) for a persistent base tree under I0. No initial part support is needed. -/
theorem DetThru.thrF (acts : Machine.Acts M.PersAct b) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) : DetThru M sem D b.thrF p :=
  (DeterministicThroughProofs.both_thrF hw he hs hi acts h0 hb det).1

/-- A supported return satisfies the predicate without a progress law on base actions. -/
theorem DetThru.ret {x : X} (hx : Supports (↑D : Set A) x) :
    DetThru M sem D (Tree.ret x) p :=
  (DeterministicThroughProofs.both_ret hw he hs hi hx).1

/-- §7.14 (T1) for a persistent base tree under I0. No initial part support is needed. -/
theorem DetThruDone.thrF (acts : Machine.Acts M.PersAct b) (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hb : Supports (↑D : Set A) b) (det : M.Det b {p.1}) : DetThruDone M sem D b.thrF p :=
  (DeterministicThroughProofs.both_thrF hw he hs hi acts h0 hb det).2

/-- A supported return satisfies the predicate without a progress law on base actions. -/
theorem DetThruDone.ret {x : X} (hx : Supports (↑D : Set A) x) :
    DetThruDone M sem D (Tree.ret x) p :=
  (DeterministicThroughProofs.both_ret hw he hs hi hx).2

end SSA.Pool

namespace SSA.SC.Pool
export _root_.SSA.Pool (through_of_exit_total)
end SSA.SC.Pool

namespace SSA.SC.Pool.DetThru
export _root_.SSA.Pool.DetThru (thrF ret)
end SSA.SC.Pool.DetThru

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DetThruDone (thrF ret)
end SSA.SC.Pool.DetThruDone
