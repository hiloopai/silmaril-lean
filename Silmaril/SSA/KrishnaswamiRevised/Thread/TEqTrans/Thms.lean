module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqTrans.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqTrans

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqTrans.lean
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
  {Q Q₁ Q₂ : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp₁ Sp₂ : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D₁ D₂ : Finset 𝔸} {c c' c'' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- Two related pairs of ends with the same middle are related, for the names `G` that the two
outer ends know, at which their thread nodes are safe. -/
theorem TEqRev.endRel_comp (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp)
    {G G₁ G₂ : Finset 𝔸} {e e' e'' : Tree.End 𝔸 Fml S X} (hG : G ⊆ G₁ ∪ G₂)
    (hp : supp p ⊆ G)
    (h₁ : EndRel sem (M.TEqRev sem) Q₁ Sp₁ G₁ e e' p)
    (h₂ : EndRel sem (M.TEqRev sem) Q₂ Sp₂ G₂ e' e'' p)
    (hs : ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr t → M.SafeDRev sem Q Sp G t.1 p)
    (hs'' : ∀ t : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e'' = Sum.inr t → M.SafeDRev sem Q Sp G t.1 p) :
    EndRel sem (fun Q Sp D c c' p => M.TransRelRev sem Q Sp D c c' p ∨ M.TEqRev sem Q Sp D c c' p)
      Q Sp G e e'' p :=
  TEqRev.proof_endRel_comp hE hW hsem hQ hSp hG hp h₁ h₂ hs hs''

/-- The composite of two equalities at the type that know other names: `c ≈_T c'` knowing `D₁`
and `c' ≈_T c''` knowing `D₂` give `c ≈_T c''` knowing `D`, if `c` and `c''` are safe knowing
`D`.  The postconditions of the two equalities are any. -/
theorem TEqRev.trans' (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp) (hD : D ⊆ D₁ ∪ D₂) (hp : supp p ⊆ D)
    (h₁ : M.TEqRev sem Q₁ Sp₁ D₁ c c' p) (h₂ : M.TEqRev sem Q₂ Sp₂ D₂ c' c'' p)
    (hs : M.SafeDRev sem Q Sp D c p) (hs'' : M.SafeDRev sem Q Sp D c'' p) :
    M.TEqRev sem Q Sp D c c'' p :=
  TEqRev.proof_trans' hE hI hW hsem hQ hSp hD hp h₁ h₂ hs hs''

/-- (G5) (a), transitivity, for postconditions that are monotone in the names known. -/
theorem TEqRev.trans (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp)
    (h₁ : M.TEqRev sem Q Sp D c c' p) (h₂ : M.TEqRev sem Q Sp D c' c'' p) :
    M.TEqRev sem Q Sp D c c'' p :=
  TEqRev.trans' hE hI hW hsem hQ hSp Finset.subset_union_left h₁.unfold.part h₁ h₂
    h₁.unfold.safe h₂.unfold.safe'

/-- Names can be forgotten: two trees that are equal at the type knowing `D₁`, for any
postconditions, and are safe knowing `D`, are equal at the type knowing `D`. -/
theorem TEqRev.forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQ : Monotone Q) (hSp : Monotone Sp)
    (hp : supp p ⊆ D) (h : M.TEqRev sem Q₁ Sp₁ D₁ c c' p)
    (hs : M.SafeDRev sem Q Sp D c p) (hs' : M.SafeDRev sem Q Sp D c' p) : M.TEqRev sem Q Sp D c c' p :=
  TEqRev.proof_forget hE hI hW hsem hQ hSp hp h hs hs'

/-- (K3) (i) for `≈_T`: names that are not names of the trees, of the part or of the
postconditions are forgotten, and at the end the names of the part are known. -/
theorem TEqRev.forget_names (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)}
    {S₀ : Set (Part 𝔸 W Fml)} {s : Finset 𝔸} (hQ : Supports (↑D : Set 𝔸) Q₀)
    (hS : Supports (↑D : Set 𝔸) S₀) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hp : supp p ⊆ D)
    (h : M.TEqRev sem (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c c' p) :
    M.TEqRev sem (namesPost Q₀) (namesStop S₀) D c c' p :=
  TEqRev.proof_forget_names hE hI hW hsem hQ hS hc hc' hp h

end Machine

end SSA
