module

public import Silmaril.SSA.Krishnaswami.Thread.TEqThrF.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqThrF

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqThrF.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- A tree of the model before a continuation: if the whole is safe, the tree of the model is
safe for the postcondition `contPost`, and for any postcondition of `stop`. -/
theorem SafeD.thrF_bind_inv {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {a : Tree S.R X} (ha : Supports (↑D : Set 𝔸) a)
    (hs : M.SafeD sem Q' Sp D (Tree.bind (Tree.thrF a) d) p) :
    M.SafeD sem (M.contPost sem Q' Sp d p.2) Sp' D (Tree.thrF a) p :=
  SafeD.proof_thrF_bind_inv ha hs

/-- **Two trees of the model before one continuation.**  If the two trees agree along frames at
the state of the part, and both wholes are safe, the wholes are equal at the type.  The locks of
the part of the entry have precise formulas. -/
theorem TEq.thrF_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsemL : ∀ φ p, p ∈ sem φ → LocksPrecise sem p) (hQ : Monotone Q') (hSp : Monotone Sp)
    {a a' : Tree S.R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D)
    (hL : LocksPrecise sem p) (ha : Supports (↑D : Set 𝔸) a) (ha' : Supports (↑D : Set 𝔸) a')
    (hd : FunSupports (↑D : Set 𝔸) d)
    (hs : M.SafeD sem Q' Sp D (Tree.bind (Tree.thrF a) d) p)
    (hs' : M.SafeD sem Q' Sp D (Tree.bind (Tree.thrF a') d) p)
    (hag : M.AgreeNom D a a' p.1) :
    M.TEq sem Q' Sp D (Tree.bind (Tree.thrF a) d) (Tree.bind (Tree.thrF a') d) p :=
  TEq.proof_thrF_bind hE hI hW hsemL hQ hSp hp hL ha ha' hd hs hs' hag

end Machine

end SSA
