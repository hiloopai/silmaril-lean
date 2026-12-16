module

public import Silmaril.SSA.Krishnaswami.Thread.TEqSmul.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqSmul

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqSmul.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- `≈_T` is equivariant.  The postconditions of the permuted threads have the permuted parts of
the postconditions. -/
theorem TEqRev.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (h : M.TEqRev sem Q Sp D c c' p) :
    M.TEqRev sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  TEqRev.proof_smul hE hsem π hQ hSp h

/-- `≈_T` is equivariant, with the image of the postconditions. -/
theorem TEqRev.smul_image (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : M.TEqRev sem Q Sp D c c' p) :
    M.TEqRev sem (fun D' => π • Q (D'.map π⁻¹.toEmbedding))
      (fun D' => π • Sp (D'.map π⁻¹.toEmbedding)) (D.map π.toEmbedding) (π • c) (π • c')
      (π • p) :=
  TEqRev.proof_smul_image hE hsem π h

end Machine

end SSA
