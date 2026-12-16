module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawDetachFork.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Joins
import Silmaril.Proofs.SSA.Refinement.Reorder.DetachEarly
import Silmaril.Proofs.SSA.Refinement.Reorder.DetachLate
import Silmaril.Proofs.SSA.Refinement.Reorder.DetachFork

/-!
# Reordering SC joins and detaches on the no-fault domain

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.3, 4.12,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Reorder

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {a b : 𝔸} {p : Part 𝔸 W Fml}
  (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))

include hw he hs in
/-- Join two handles in either order. Neither child is required to finish.
A joint deadlock is matched at the same observer state, possibly at a different join. -/
theorem join_join {r : Tree (thrSigF 𝔸 Fml S).R X}
    (l : Domain M sem Sp D (joinN a (joinN b r)) p)
    (h : Domain M sem Sp D (joinN b (joinN a r)) p) :
    NoFault.EquivS M sem Sp D (joinN a (joinN b r)) (joinN b (joinN a r)) p :=
  ⟨Proofs.Handles.joins hw he hs l h, Proofs.Handles.joins hw he hs h l⟩

include hw he hs in
/-- Exchange detach with join, detach, newlock, acquire, release or destroy.
Keep the reply of the other operation for the continuation. -/
theorem detach_past {k : ThrKind.{u}} {arg : (thrSigF 𝔸 Fml S).Arg (.inr k)}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr k, arg⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (f : k ≠ .fork) (s : k ≠ .stop)
    (l : Domain M sem Sp D (detachN a (Tree.node ⟨.inr k, arg⟩ κ)) p)
    (h : Domain M sem Sp D (Tree.node ⟨.inr k, arg⟩ fun x => detachN a (κ x)) p) :
    NoFault.EquivS M sem Sp D (detachN a (Tree.node ⟨.inr k, arg⟩ κ))
      (Tree.node ⟨.inr k, arg⟩ fun x => detachN a (κ x)) p :=
  ⟨Proofs.Handles.early hw he hs (fun _ _ => da_mid f s) l h,
    Proofs.Handles.late hw he hs f s h l⟩

include hw he hs in
/-- Move detach past fork in the parent only. The child gets the same
part and runs the same tree. The parent's continuation may use the fresh handle. -/
theorem detach_fork {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (l : Domain M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Q)⟩ κ)) p)
    (h : Domain M sem Sp D (Tree.node ⟨.inr .fork, (P, Q)⟩ (detachK a κ)) p) :
    NoFault.EquivS M sem Sp D (detachN a (Tree.node ⟨.inr .fork, (P, Q)⟩ κ))
      (Tree.node ⟨.inr .fork, (P, Q)⟩ (detachK a κ)) p :=
  ⟨Proofs.Handles.early hw he hs (fun _ _ => daf_mid) l h,
    Proofs.Handles.fork_late hw he hs h l⟩

end SSA.Refinement.Reorder
