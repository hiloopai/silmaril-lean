module

public import Silmaril.SSA.RunEffects.Bounds.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Thms
import Silmaril.Proofs.SSA.RunEffects.Sequence

/-!
# Sequencing a read-only prefix

Silmaril proof of the read-only sequencing proposal in Neel Krishnaswami's
`notes/concurrent/invariant-safety.md` §6 (M5), using his sequencing laws.
-/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  {Mid : Set (X × Part A W F)}
include hw he hs

/-- A return bound can be chosen in the post, unless bottom suffices. -/
theorem Ro.matchPost (ro : Ro M sem (fun _ => ∅) D c p)
    (v : ValidRuns M sem (fun _ => Mid) (fun _ => ∅) D c p) :
    (∃ x, (x,p) ∈ Mid ∧ LeRet M sem D c (Tree.ret x) p) ∨ LeRet M sem D c ⊥ p :=
  Proofs.matchPost hw he hs ro v

variable (hp : ∀ a, M.PersAct a) (hi : M.NoInvent)
  {Y : Type u} [Nominal A Y] {k : X → Tree (thrSigF A F S).R Y}
  {π : Pred} {Q : Set (Y × Part A W F)}
include hp hi

/-- Check the continuation only on admitted, initially supported returns at the original part. -/
theorem Holds.bind_ro (hk : FunSupports (↑D : Set A) k)
    (ro : Ro M sem (fun _ => ∅) D c p)
    (v : ValidRuns M sem (fun _ => Mid) (fun _ => ∅) D c p)
    (next : ∀ x, Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X) → (x,p) ∈ Mid →
      Holds M sem (fun _ => ∅) D (k x) p π ∧ ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (k x) p) :
    Holds M sem (fun _ => ∅) D (c.bind k) p π ∧
      ValidRuns M sem (fun _ => Q) (fun _ => ∅) D (c.bind k) p :=
  Proofs.bind_ro hw he hs hp hi hk ro v next

end SSA.RunEffects
