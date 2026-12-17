module

public import Silmaril.SSA.RunEffects.DetLoop.Nonexit.Defs
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Nonexit

/-! From finite nonexit bounds to a single bound for all five SC observations. -/

public section

namespace SSA.RunEffects.DetLoop

universe u
open Nom SepAlg Pool
open scoped ProdAlg Pointwise

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

/-- A base tree that can relinquish the machine resource and retain the
tokens at bottom bounds even infinitely many marked interactions. Joint
deadlock is excluded separately by nonblocking. -/
theorem nonexit_le (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (bounds : NonexitBounds M sem D c p) (release : Releases M sem D b p)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p)
    (upper : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D b.thrF p)
    (nb : NbR M sem (fun _ => ∅) D c p) : LeRet M sem D c b.thrF p :=
  Proofs.nonexit_le hs hw he bounds release valid upper nb

end SSA.RunEffects.DetLoop
