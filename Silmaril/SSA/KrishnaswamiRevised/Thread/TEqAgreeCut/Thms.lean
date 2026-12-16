module

public import Silmaril.SSA.Krishnaswami.Thread.TEqAgreeCut.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqRefl.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqAgreeCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqAgreeCut.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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
at the type**, at a part whose names are known.  The postconditions are monotone in the names
known. -/
theorem TEqRev.of_agreeNom_cut (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hQ : Monotone Q) (hSp : Monotone Sp) (hp : supp p ⊆ D) (hs : M.SafeDRev sem Q Sp D c p)
    (hs' : M.SafeDRev sem Q Sp D c' p) (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) :
    M.TEqRev sem Q Sp D c c' p :=
  TEqRev.proof_of_agreeNom_cut hE hI hW hQ hSp hp hs hs' hag

end Machine

end SSA
