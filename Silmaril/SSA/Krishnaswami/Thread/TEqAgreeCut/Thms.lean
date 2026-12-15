module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqAgreeCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqAgreeCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Two safe thread trees whose first segments agree along frames are equal at a type
(notes/concurrent/theorems.md (G5), (L3) (d))

`Machine.TEq.thrF` is this for two trees of the model.  Here the two trees are any thread trees:
if the first segments agree along frames, with the same ends, then the trees are equal at the
type.  An end that is a thread node is one tree on both sides, and it is equal to itself by
reflexivity (`TEq.refl`), so the locks of the part have precise formulas.

* `TEq.of_agreeNom_cut`: the statement.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **Two safe thread trees whose first segments agree along frames, with the same ends, are equal
at the type**, at a part whose names are known and whose locks have precise formulas.  The
postconditions are monotone in the names known. -/
theorem TEq.of_agreeNom_cut (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q) (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (hL : LocksPrecise sem p) (hs : M.SafeD sem Q Sp D c p)
    (hs' : M.SafeD sem Q Sp D c' p) (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) :
    M.TEq sem Q Sp D c c' p :=
  TEq.proof_of_agreeNom_cut hE hI hW hsemL hQ hSp hp hL hs hs' hag

end Machine

end SSA
