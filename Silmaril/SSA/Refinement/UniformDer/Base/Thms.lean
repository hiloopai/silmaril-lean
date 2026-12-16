module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Local.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolUnbridgeOrder.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
import Silmaril.Proofs.SSA.Refinement.UniformDer.Base

/-!
# Reflect local pool equality into typed equality

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.UniformDer

open Nom Pool
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  {c d : Tree (thrSigF A F S).R X}

/-- A local tree, including an infinite one, is the lift of its base projection. -/
theorem lift_local (h : Machine.Acts (M.LocalNode F) c) : c = Tree.thrF (Tree.exits c) :=
  Proofs.lift_local h

/-- Compare at empty tokens to obtain typed equality with the original tokens and post. -/
theorem reflect (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
    (hf : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {Q : Finset A → Set (X × Part A W F)} (hp : supp p ⊆ D)
    (hc : Machine.Acts (M.LocalNode F) c) (hd : Machine.Acts (M.LocalNode F) d)
    (sc : M.SafeDRev sem Q (fun _ => ∅) D c p) (sd : M.SafeDRev sem Q (fun _ => ∅) D d p)
    (eq : Pool.EquivRev M sem D c d (p.1, SepAlg.emp)) :
    M.TEqRev sem Q (fun _ => ∅) D c d p :=
  Proofs.reflect hw he hi hf hp hc hd sc sd eq

end SSA.Refinement.UniformDer
