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

variable {c : Tree (thrSigF A F S).R X} {Mid : Finset A → Set (X × Part A W F)}
  {Sp₀ : Finset A → Set (Part A W F)}
  (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent) (hsem : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hM hE hI hsem

/-- Append a stop to a valid, nonblocking prefix. Its own stops must be
allowed by the new stop post. Each admitted return must leave a part
allowed to stop at all larger reservations. The return post is arbitrary. -/
theorem NbR.bind_stop (hc : ValidRuns M sem Mid Sp₀ D c p) (hn : NbR M sem Sp₀ D c p)
    (hSp : ∀ K, Sp₀ K ⊆ Sp K)
    (next : ∀ K x r, D ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
      (x, r) ∈ Mid K → ∀ L, K ⊆ L → r ∈ Sp L) :
    ValidRuns M sem Post Sp D (c.bind fun _ => Tree.stopT) p ∧
      NbR M sem Sp D (c.bind fun _ => (Tree.stopT : Tree (thrSigF A F S).R Y)) p :=
  ChildStopProofs.bind_stop hW hM hE hI hsem hc hn hSp next

/-- Discharge both tests of the child in `NbR.fork`. The prefix has no
principal stops. Each admitted return must leave the handle's resource. -/
theorem NbR.child_stop {Q : F} (hc : ValidRuns M sem Mid (fun _ => ∅) D c p)
    (hn : NbR M sem (fun _ => ∅) D c p)
    (next : ∀ K x r, D ⊆ K → Supports (↑K : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) →
      (x, r) ∈ Mid K → r ∈ sem Q) :
    ValidRuns M sem Post (fun _ => sem Q) D (c.bind fun _ => Tree.stopT) p ∧
      NbR M sem (fun _ => sem Q) D (c.bind fun _ => (Tree.stopT : Tree (thrSigF A F S).R Y)) p :=
  NbR.bind_stop hW hM hE hI hsem hc hn (fun _ => Set.empty_subset _)
    (fun K x r sub sup mem _ _ => next K x r sub sup mem)

end SSA.Pool

namespace SSA.SC.Pool.NbR
export SSA.Pool.NbR (stop bind_stop child_stop)
end SSA.SC.Pool.NbR

namespace SSA.SC.Pool.ValidRuns
export SSA.Pool.ValidRuns (stopT)
end SSA.SC.Pool.ValidRuns
