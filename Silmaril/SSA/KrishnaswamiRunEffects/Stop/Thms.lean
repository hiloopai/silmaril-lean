module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Stop

/-!
# Nonblocking at a principal stop

Silmaril extension of Neel Krishnaswami’s run predicates.
The stop post may vary with the reservation.
-/

public section
namespace SSA.RunEffects.Reserved

universe u
open Nom Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {p : Part A W F}
  {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {κ : (thrSigF A F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF A F S).R X}

/-- At a fitting start, validity excludes a faulty stop. The sole thread
can stop, after which the live pool is empty. No machine or frame laws
and no monotonicity of the stop post are required. -/
theorem nb_stop
    (hv : ValidRuns M sem Post Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p) :
    Pool.NbR M sem Sp D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p :=
  StopProofs.nb_stop hv

end SSA.RunEffects.Reserved
