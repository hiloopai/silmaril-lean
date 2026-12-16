module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqThrF.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqThrF

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqThrF.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
theorem SafeDRev.thrF_bind_inv {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {a : Tree S.R X} (ha : Supports (↑D : Set 𝔸) a)
    (hs : M.SafeDRev sem Q' Sp D (Tree.bind (Tree.thrF a) d) p) :
    M.SafeDRev sem (M.contPostRev sem Q' Sp d p.2) Sp' D (Tree.thrF a) p :=
  SafeDRev.proof_thrF_bind_inv ha hs

/-- **Two trees of the model before one continuation.**  If the two trees agree along frames at
the state of the part, and both wholes are safe, the wholes are equal at the type. -/
theorem TEqRev.thrF_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q') (hSp : Monotone Sp)
    {a a' : Tree S.R X} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} (hp : supp p ⊆ D)
    (ha : Supports (↑D : Set 𝔸) a) (ha' : Supports (↑D : Set 𝔸) a')
    (hd : FunSupports (↑D : Set 𝔸) d)
    (hs : M.SafeDRev sem Q' Sp D (Tree.bind (Tree.thrF a) d) p)
    (hs' : M.SafeDRev sem Q' Sp D (Tree.bind (Tree.thrF a') d) p)
    (hag : M.AgreeNom D a a' p.1) :
    M.TEqRev sem Q' Sp D (Tree.bind (Tree.thrF a) d) (Tree.bind (Tree.thrF a') d) p :=
  TEqRev.bind hE hI hW (monotone_contPostRev hQ hSp d p.2) hQ hSp hd hd subset_rfl
    (TEqRev.thrF hE hI hW hp ha ha' (SafeDRev.thrF_bind_inv ha hs) (SafeDRev.thrF_bind_inv ha' hs') hag)
    fun _ _ _ _ _ hp' hm => TEqRev.refl hI hW hQ hSp hp' hm.2

end Machine

end SSA
