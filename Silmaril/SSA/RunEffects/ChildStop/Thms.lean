module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms
import Silmaril.Proofs.SSA.RunEffects.ChildStop

/-!
# Stopping a child on SC runs

Silmaril lemmas for **Neel Krishnaswami**’s `Tree.stopT` and `Pool.NbR`.
The imported bind rule is his `lean/SSA/SC/Thread/EffRBind.lean` at
`94785256fc1e5de0db30162f6e0627b0279c56d8`.
-/

public section

namespace SSA.Pool

open Nom
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {Post : Finset A → Set (Y × Part A W F)}
  {Sp : Finset A → Set (Part A W F)}

/-- Validity of a principal stop suffices for nonblocking at the same stop post. -/
theorem NbR.stop (hv : ValidRuns M sem Post Sp D Tree.stopT p) :
    NbR M sem Sp D (Tree.stopT : Tree (thrSigF A F S).R Y) p :=
  ChildStopProofs.stop hv

/-- A stop is valid for any return post if its part is admitted at every
extension of the known names. Other parts need no monotonicity. -/
theorem ValidRuns.stopT (mem : ∀ K, D ⊆ K → p ∈ Sp K) :
    ValidRuns M sem Post Sp D Tree.stopT p :=
  ChildStopProofs.valid_stop mem

end SSA.Pool

namespace SSA.SC.Pool.NbR
export SSA.Pool.NbR (stop)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.ValidRuns
export SSA.Pool.ValidRuns (stopT)
end SSA.SC.Pool.ValidRuns
