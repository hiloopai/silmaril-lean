module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.ImmediateJoin

/-!
# Serializing a fork immediately followed by a join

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

variable {D : Finset 𝔸} {P Q : Fml} {Z : Type u} {p : Part 𝔸 W Fml}
  {κs : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
  {c : Tree (thrSigF 𝔸 Fml S).R Z} {r : Tree (thrSigF 𝔸 Fml S).R X}

/-- Run the child body inline when the parent immediately joins its fresh
handle. The body's own forked children do not return. The body may block
or diverge. Neither locality nor totality is needed. -/
theorem fork_join (hw : NomSepAlg.W1 𝔸 W) (he : M.Equivariant)
    (hs : ∀ (π : FinPerm 𝔸) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
    (kids : Tree.ChildStops c)
    (parallel : Domain M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r)) p)
    (serial : Domain M sem (fun _ => ∅) D (c.bind fun _ => r) p) :
    NoFault.EquivS M sem (fun _ => ∅) D (Tree.node ⟨.inr .fork, (P, Q)⟩ (fjK κs c r))
      (c.bind fun _ => r) p :=
  Proofs.Inline.fork_join hw he hs kids parallel serial

end SSA.Refinement.Reorder
