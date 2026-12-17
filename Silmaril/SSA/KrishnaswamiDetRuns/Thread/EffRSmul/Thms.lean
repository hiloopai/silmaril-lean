module

public import Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Thread.EffR.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDetRuns.Thread.EffRSmul

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/EffRSmul.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1.
   See NOTICES/KrishnaswamiSSA and docs/ssa/ssa-v2/krishnaswami-det-runs-thread.md. -/

public section

universe u

namespace SSA.V4b3f8f5b.SC.Pool

open Nom SepAlg
open _root_.SSA.Pool hiding DetR UnitR
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
variable {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Rename the witnesses, intermediate post and feedback invariant. -/
theorem DetR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : DetR M sem D c p) :
    DetR M sem (D.map π.toEmbedding) (π • c) (π • p) :=
  DetR.proof_smul hE hsem π h

/-- All three effects are equivariant. -/
theorem UnitR.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {ϖ : Pred} (h : UnitR M sem ϖ D c p) :
    UnitR M sem ϖ (D.map π.toEmbedding) (π • c) (π • p) :=
  UnitR.proof_smul hE hsem π h

end SSA.V4b3f8f5b.SC.Pool
