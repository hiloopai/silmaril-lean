module

public import Silmaril.SSA.Krishnaswami.Thread.TEqSmul.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqSmul

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqSmul.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Gives

variable {sem : Fml → Set (Part 𝔸 W Fml)} {G G' : Finset 𝔸} {p p' : Part 𝔸 W Fml}
  {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k} {r : ThrKind.Ret 𝔸 k} {m : EndMode Fml}

/-- What the clause of a thread node gives, permuted, is what the clause of the permuted node
gives. -/
theorem Gives.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : Gives sem G p k v r m G' p') :
    Gives sem (G.map π.toEmbedding) (π • p) k (π • v) (π • r) (m.perm π) (G'.map π.toEmbedding)
      (π • p') :=
  Gives.proof_smul hsem π h

end Gives

section Rel

variable {sem : Fml → Set (Part 𝔸 W Fml)} {R R' : TEqRel 𝔸 S W Fml X}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {G : Finset 𝔸} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {e e' : Tree.End 𝔸 Fml S X}
  {p : Part 𝔸 W Fml}

/-- Related continuations of a node, permuted: those of the permuted node, for a relation that
has the permuted trees of the first. -/
theorem NodeRel.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hR : ∀ (m : EndMode Fml) G' c c' p', R (m.post Q) (m.stop sem Sp) G' c c' p' →
      R' ((m.perm π).post Q') ((m.perm π).stop sem Sp') (G'.map π.toEmbedding) (π • c) (π • c')
        (π • p'))
    (h : NodeRel sem R Q Sp G k v κ κ' p) :
    NodeRel sem R' Q' Sp' (G.map π.toEmbedding) k (π • v) (fun r => π • κ (π⁻¹ • r))
      (fun r => π • κ' (π⁻¹ • r)) (π • p) :=
  NodeRel.proof_smul hsem π hR h

/-- Related ends, permuted. -/
theorem EndRel.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hR : ∀ (m : EndMode Fml) G' c c' p', R (m.post Q) (m.stop sem Sp) G' c c' p' →
      R' ((m.perm π).post Q') ((m.perm π).stop sem Sp') (G'.map π.toEmbedding) (π • c) (π • c')
        (π • p'))
    (h : EndRel sem R Q Sp G e e' p) :
    EndRel sem R' Q' Sp' (G.map π.toEmbedding) (π • e) (π • e') (π • p) :=
  EndRel.proof_smul hsem π hR h

end Rel

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- `≈_T` is equivariant.  The postconditions of the permuted threads have the permuted parts of
the postconditions. -/
theorem TEq.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (h : M.TEq sem Q Sp D c c' p) :
    M.TEq sem Q' Sp' (D.map π.toEmbedding) (π • c) (π • c') (π • p) :=
  TEq.proof_smul hE hsem π hQ hSp h

/-- `≈_T` is equivariant, with the image of the postconditions. -/
theorem TEq.smul_image (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) (h : M.TEq sem Q Sp D c c' p) :
    M.TEq sem (fun D' => π • Q (D'.map π⁻¹.toEmbedding))
      (fun D' => π • Sp (D'.map π⁻¹.toEmbedding)) (D.map π.toEmbedding) (π • c) (π • c')
      (π • p) :=
  TEq.proof_smul_image hE hsem π h

end Machine

end SSA
