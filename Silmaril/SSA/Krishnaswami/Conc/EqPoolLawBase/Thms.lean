module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolLawBase.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.EqPoolLawBase

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolLawBase.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A tree of the model before a continuation: if the whole is safe, the tree of the model is
safe, for any result, and it does not stop its thread. -/
theorem SafeD.thrF_of_bind {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
    {a : Tree S.R X} {p : Part 𝔸 W Fml} (ha : Supports (↑D : Set 𝔸) a)
    (hs : M.SafeD sem Q' Sp D (Tree.bind (Tree.thrF a) d) p) :
    M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.thrF a) p :=
  SafeD.proof_thrF_of_bind ha hs

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- Two regions whose trees are two trees of the model before one continuation show the same as
pools, at each part of a precondition at which both are valid, if the two trees of the model
agree along frames at the state of the part.  The agreement may use that the two trees of the
model are safe as thread trees with the part. -/
theorem poolEqAt_of_agree (hB : PoolBridge T) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) {L : LTyR T.parts Γ l}
    {s s' : CTm T Γ l .reg} {P : CAssn T Γ} (hv : CValidReg L s P) (hv' : CValidReg L s' P)
    (h : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
        s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
        Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
        (Pool.SafeRet I.Mt T.sem D (Tree.thrF a) q.1 →
          Pool.SafeRet I.Mt T.sem D (Tree.thrF a') q.1 → I.Mt.AgreeNom D a a' q.1.1)) :
    PoolEqAt s s' P :=
  proof_poolEqAt_of_agree hB hE hI hW1 hL hv hv' h

end Ref

end SSA
