module

public import Silmaril.SSA.NonblockingPaths.Op.Thms
public import Silmaril.SSA.ConcurrentAudit.Frame.Thms
public import Silmaril.SSA.Krishnaswami.Par.Triple.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

import Silmaril.Proofs.SSA.ConcurrentAudit.Stationary

/-! New bridges for Neel Krishnaswami's *ssa-v2*, concurrent model §5.8
and the last step of P9. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.ConcurrentAudit

open Nom SepAlg Machine
open scoped ProdAlg

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {J K : Tree S.R X → W → Prop} {h w : W}
  {c c' : Tree S.R X} {D : Finset A}

/-- For supported trees in named agreement, equality of fixed-state outcomes
is equivalent to agreement on faulting. -/
theorem stationary_iff (he : M.Equivariant) (hi : M.NoInvent)
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (ag : M.AgreeNom D c c' w) :
    M.out c w = M.out c' w ↔ (M.Faults c w ↔ M.Faults c' w) :=
  Proofs.stationary_iff he hi sc sc' ag

/-- For movable trees, named agreement at one part implies ordinary
agreement at every compatible extension. -/
theorem fixed_agreement (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (hj : M.PersInv J) (hc : J c h) (hk : M.PersInv K) (hc' : K c' h)
    (ag : M.AgreeNom D c c' h) : M.Agree c c' {h} :=
  Proofs.fixed_agreement he hi w1 sc sc' hj hc hk hc' ag

/-- Moving read-only behavior gives the original framed read-only predicate. -/
theorem fixed_ro (he : M.Equivariant) (hi : M.NoInvent) (sc : Supports (↑D : Set A) c)
    (ro : M.psiRo X D c h) : M.Ro c {h} :=
  Proofs.fixed_ro he hi sc ro

/-- Moving nonblocking behavior of a movable tree gives the original
framed predicate, including its bound on the names of every exit. -/
theorem fixed_nb (hi : M.NoInvent) (sc : Supports (↑D : Set A) c)
    (hj : M.PersInv J) (hc : J c h) (nb : M.psiNb X D c h) : M.Nb D c {h} :=
  Proofs.fixed_nb hi sc hj hc nb

/-- P9. Token-free pool equivalence of embedded base trees gives fixed-frame
agreement, without a separate persistence premise. -/
theorem pool_fixed {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}
    (he : M.Equivariant) (hi : M.NoInvent) (w1 : NomSepAlg.W1 A W)
    (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (sc : Supports (↑D : Set A) c) (sc' : Supports (↑D : Set A) c')
    (eq : Pool.Equiv M sem D (Tree.thrF c) (Tree.thrF c') (h, emp)) :
    M.Agree c c' {h} :=
  Proofs.pool_fixed he hi w1 hs sc sc' eq

open NonblockingPaths.Op

/-- At a frame incompatible with the initial part, return can still exit.
An action node can neither exit nor diverge there if the frame stands still. -/
theorem incompatible_start {a : S.Act} {k : S.R a → Tree S.R X} {g : W}
    (bad : ¬ ∃ w, Join h g w) :
    (∀ x : X, M.AExits (stationary A g) D (Tree.ret x) h .unit ∅ ∅ x h .unit) ∧
      ¬ M.AEnds (stationary A g) D (Tree.node a k) h .unit .unit :=
  Proofs.incompatible_start bad

/-- Removing initial fit from `NbAt` adds exactly universal compatibility
for any tree headed by an action. The empty part has that compatibility. -/
theorem nb_without_fit_iff {a : S.Act} {k : S.R a → Tree S.R X} :
    (∀ (E : Env A W) [MulAction (FinPerm A) E.Q] (G : Finset A) (q q' : E.Q),
      D ∪ supp h ⊆ G → E.Named G → Supports (↑G : Set A) q →
      ∀ B N c' h', M.ARuns E G (Tree.node a k) h q B N c' h' q' →
        M.AEnds E G (Tree.node a k) h q q') ↔
      M.NbAt D (Tree.node a k) h ∧ ∀ g, ∃ w, Join h g w :=
  Proofs.nb_without_fit_iff

end SSA.ConcurrentAudit
