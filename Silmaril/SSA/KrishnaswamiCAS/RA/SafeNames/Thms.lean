module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafeNames.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.SafeNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeNames.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-- A formula that is precise at each view, permuted, is precise at each view. -/
theorem RPrecise.smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸) {P : Fml} (h : RPrecise semR P) : RPrecise semR (π • P) :=
  RPrecise.proof_smul hsem π h

/-! ## The steps of an equivariant machine at a view -/

/-- An action at a view that does not fault does not fault after a permutation. -/
theorem step_smul_ne_none (hE : MR.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k}
    {V : RA.View 𝔸} {m : Mem} (h : MR.step (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m ≠ none) :
    MR.step (⟨k, (π • v, π • V)⟩ : (S.withView 𝔸).Act) (π • m) ≠ none :=
  proof_step_smul_ne_none hE π h

/-- A step of an action at a view, permuted. -/
theorem actStep_smul (hE : MR.Equivariant) (π : FinPerm 𝔸) {k : S.Kind} {v : S.Arg k}
    {V V' : RA.View 𝔸} {m m' : Mem} {B : Finset 𝔸} {b : S.Ret k}
    (h : MR.ActStep (⟨k, (v, V)⟩ : (S.withView 𝔸).Act) m B (b, V') m') :
    MR.ActStep (⟨k, (π • v, π • V)⟩ : (S.withView 𝔸).Act) (π • m) (B.map π.toEmbedding)
      (π • b, π • V') (π • m') :=
  proof_actStep_smul hE π h

/-! ## Equivariance of RA-safety -/

section Smul

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V V' : RA.View 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml}

/-- RA-safety along equations. -/
theorem RSafeD.cast (hs : RSafeD MR semR Q Sp D V c p) (hD : D = D') (hV : V = V') (hc : c = c')
    (hp : p = p') : RSafeD MR semR Q Sp D' V' c' p' :=
  RSafeD.proof_cast hs hD hV hc hp

/-- RA-safety is equivariant.  The postconditions of the permuted thread have the permuted results,
views and parts of the postconditions. -/
theorem RSafeD.smul (hE : MR.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : RSafeD MR semR Q Sp D V c p) :
    RSafeD MR semR Q' Sp' (D.map π.toEmbedding) (π • V) (π • c) (π • p) :=
  RSafeD.proof_smul hE hsem π hQ hSp hs

end Smul

/-! ## The names of the part are known at the end -/

section Names

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- **The law of known names.**  If the names of the part are known at the start, they are known
at the end, for any postconditions.  After an action the thread knows the names of the whole
memory, and its part is a part of it.  A child of a `fork` keeps its postconditions. -/
theorem RSafeD.names (hW1 : NomSepAlg.W1 𝔸 Mem) (hs : RSafeD MR semR Q Sp D V c p)
    (hp : supp p ⊆ D) :
    RSafeD MR semR (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p :=
  RSafeD.proof_names hW1 hs hp

end Names

/-- **Forgetting names.**  Names that are not names of the tree, of the view, of the part or of the
postconditions can be forgotten, and at the end the names of the part are known. -/
theorem RSafeD.forget_names (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    {Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)} {S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)}
    {D s : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hs : RSafeD MR semR (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) :
    RSafeD MR semR (namesPostR Q₀) (namesStopR S₀) D V c p :=
  RSafeD.proof_forget_names hE hW1 hsem hQ hS hc hV hp hs

end RAV

end SSA
