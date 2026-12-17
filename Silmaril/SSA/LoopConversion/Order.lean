module

public import Silmaril.SSA.LoopConversion.Frames
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

import Silmaril.Proofs.SSA.LoopConversion.Order

/-! Exact reduction of the five pool tests on the confined fragment. -/

public section
universe u
namespace SSA.LoopConversion

open Nom SepAlg Machine

variable {A W X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} [Nominal A X] (hw : NomSepAlg.W1 A W)
  {c d : Tree S.R X} {h v : W} {E : Env A W} {q r : E.Q} {B D N : Finset A} {x : X}

open scoped ProdAlg

variable {F : Type u} [Nominal A F] {sem : F → Set (Part A W F)}

include hw

/-- Safety with the split determined follows from absence of faults on the owned part. -/
theorem safe {p : Part A W F} (sc : Supports (↑D : Set A) c) (hc : Confined M c p.1) :
    Pool.SafeRetRev M sem D (Tree.thrF c) p :=
  Proofs.safe hw sc hc

/-- Named tests along changing frames reduce to inclusion of autonomous outcomes. -/
theorem refNom_iff (hc : Confined M c h) (hd : Confined M d h) (hk : supp h ⊆ D) :
    M.RefNom D c d h ↔
      (∀ o, M.ExitsTo c h o → M.ExitsTo d h o) ∧ (M.Diverges c h → M.Diverges d h) :=
  Proofs.refNom_iff hw hc hd hk

/-- Exact test for the switched run order. No frame bound or termination premise is needed. -/
theorem leRet_iff (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (sc : Supports (↑D : Set A) c) (sd : Supports (↑D : Set A) d)
    (hc : Confined M c h) (hd : Confined M d h) (hk : supp h ⊆ D) :
    Pool.LeRet M sem D (Tree.thrF c) (Tree.thrF d) (h, emp) ↔
      (∀ o, M.ExitsTo c h o → M.ExitsTo d h o) ∧ (M.Diverges c h → M.Diverges d h) :=
  Proofs.leRet_iff hw hE hI hsem h0 sc sd hc hd hk

end SSA.LoopConversion
