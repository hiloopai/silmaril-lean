module

public import Silmaril.SSA.NonblockingPaths.Op.Defs
import Silmaril.Proofs.SSA.NonblockingPaths.Op

/-!
# Exact frame condition for one action

Neel Krishnaswami's `Machine.psiNb_op` uses persistence and nonempty
outcomes. These new equivalences identify the existential part of
frame preservation needed for the nonblocking observation in L3(a).
-/

public section

universe u

namespace SSA.NonblockingPaths.Op

open Nom SepAlg

variable {A W : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {a : S.Act} {h g w : W} {D : Finset A}

/-- A stationary frame can be tested once its names are known. -/
theorem stationary_named (hg : supp g ⊆ D) : (stationary A g).Named D :=
  Proofs.stationary_named hg

/-- The only possible completion is one legal step followed by a return. -/
theorem stationary_iff (hj : Join h g w) :
    M.AEnds (stationary A g) D (Tree.op a) h .unit .unit ↔ EnabledIn M a w g D :=
  Proofs.stationary_iff hj

/-- Stationary tests suffice even for moving observers of a single action.
The names to avoid can grow as the observer moves. -/
theorem nbAt_iff :
    M.NbAt D (Tree.op a) h ↔ ∀ g w, Join h g w → ∀ F, EnabledIn M a w g F :=
  Proofs.nbAt_iff

/-- One possible frame-preserving step, fresh for any prescribed finite
set, suffices in every frame. Necessity uses the empty observer path. -/
theorem psiNb_iff :
    M.psiNb (S.R a) D (Tree.op a) h ↔ ∀ g w, Join h g w → ∀ F, EnabledIn M a w g F :=
  Proofs.psiNb_iff

end SSA.NonblockingPaths.Op
