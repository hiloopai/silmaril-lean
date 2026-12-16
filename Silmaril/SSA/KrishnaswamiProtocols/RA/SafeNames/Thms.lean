module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafeNames.Thms
public import Silmaril.SSA.Krishnaswami599.RA.SafeLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.SafeNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafeNames.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type}
  [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 Mem Fml} {X : Type} [Nominal 𝔸 X]

/-! ## One unfolding, permuted -/

section SmulMap

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D' : Finset 𝔸}
  {V' : RA.View 𝔸} {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 Mem Fml}

/-- One unfolding along a permutation, for any two relations.  The subtrees of the
unfolding before the permutation are in `R₀`; those after it are asked to be in `R`. -/
theorem RSafeDF.smul_map (hE : MR.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸) {R₀ R : RSafeRel 𝔸 S Mem Fml X}
    (hF : RSafeDF MR semR R₀ Q Sp (D'.map π⁻¹.toEmbedding) (π⁻¹ • V') (π⁻¹ • c') (π⁻¹ • p'))
    (hQ : ∀ y, y ∈ Q (D'.map π⁻¹.toEmbedding) → π • y ∈ Q' D')
    (hSp : ∀ y, y ∈ Sp (D'.map π⁻¹.toEmbedding) → π • y ∈ Sp' D')
    (hmain : ∀ (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸) (c₀ : Tree (thrSigF 𝔸 Fml S).R X)
      (p₀ : Part 𝔸 Mem Fml) (D₁ : Finset 𝔸) (V₁ : RA.View 𝔸)
      (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀ = D₁.map π⁻¹.toEmbedding → V₀ = π⁻¹ • V₁ → c₀ = π⁻¹ • c₁ → p₀ = π⁻¹ • p₁ →
      R₀ Q Sp D₀ V₀ c₀ p₀ → R Q' Sp' D₁ V₁ c₁ p₁)
    (hchild : ∀ (Qf : Fml) (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸)
      (c₀ : Tree (thrSigF 𝔸 Fml S).R X) (p₀ : Part 𝔸 Mem Fml) (D₁ : Finset 𝔸)
      (V₁ : RA.View 𝔸) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀ = D₁.map π⁻¹.toEmbedding → V₀ = π⁻¹ • V₁ → c₀ = π⁻¹ • c₁ → p₀ = π⁻¹ • p₁ →
      R₀ (fun _ => ∅) (stopPost semR (π⁻¹ • Qf)) D₀ V₀ c₀ p₀ →
      R (fun _ => ∅) (stopPost semR Qf) D₁ V₁ c₁ p₁) :
    RSafeDF MR semR R Q' Sp' D' V' c' p' :=
  RSafeDF.proof_smul_map hE hsem π hF hQ hSp hmain hchild

end SmulMap

/-! ## Equivariance of RA-safety -/

section Smul

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V V' : RA.View 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml}

/-- RA-safety is equivariant.  The postconditions of the permuted thread have the permuted results,
views and parts of the postconditions. -/
theorem RSafeD.smul_via_map (hE : MR.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : RSafeD MR semR Q Sp D V c p) :
    RSafeD MR semR Q' Sp' (D.map π.toEmbedding) (π • V) (π • c) (π • p) :=
  RSafeD.proof_smul_via_map hE hsem π hQ hSp hs

end Smul

/-! ## One unfolding, with the names of the part -/

section NamesMap

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- One unfolding with the names of the part known at the exits, for any two relations.
After an action the thread knows the names of the whole memory, and its part is a part of it.  A
child of a `fork` keeps its postconditions. -/
theorem RSafeDF.names_map (hW1 : NomSepAlg.W1 𝔸 Mem) {R₀ R : RSafeRel 𝔸 S Mem Fml X}
    (hF : RSafeDF MR semR R₀ Q Sp D V c p) (hp : supp p ⊆ D)
    (mk : ∀ (D' : Finset 𝔸) (V' : RA.View 𝔸) (c' : Tree (thrSigF 𝔸 Fml S).R X)
      (p' : Part 𝔸 Mem Fml), supp p' ⊆ D' → R₀ Q Sp D' V' c' p' →
      R (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D}) (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D})
        D' V' c' p')
    (hchild : ∀ (Qf : Fml) (D' : Finset 𝔸) (V' : RA.View 𝔸)
      (c' : Tree (thrSigF 𝔸 Fml S).R X) (p' : Part 𝔸 Mem Fml),
      R₀ (fun _ => ∅) (stopPost semR Qf) D' V' c' p' →
      R (fun _ => ∅) (stopPost semR Qf) D' V' c' p') :
    RSafeDF MR semR R (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p :=
  RSafeDF.proof_names_map hW1 hF hp mk hchild

end NamesMap

/-! ## The names of the part are known at the end -/

section Names

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- **The law of known names.**  If the names of the part are known at the start, they are known
at the end, for any postconditions.  After an action the thread knows the names of the whole
memory, and its part is a part of it.  A child of a `fork` keeps its postconditions. -/
theorem RSafeD.names_via_map (hW1 : NomSepAlg.W1 𝔸 Mem) (hs : RSafeD MR semR Q Sp D V c p)
    (hp : supp p ⊆ D) :
    RSafeD MR semR (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p :=
  RSafeD.proof_names_via_map hW1 hs hp

end Names

/-! ## One unfolding, with names forgotten -/

section ForgetMap

variable {Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)} {S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)}
  {Q' : RPostQ 𝔸 Mem Fml X} {Sp' : RPostS 𝔸 Mem Fml} {D s : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- One unfolding with the names `s` forgotten, for any two relations.  A name that a
step shows and that is forgotten is exchanged for one that is not: the subtree is then asked along
a permutation that fixes the names known (`hperm`, and `hchild` for the child of a `fork`). -/
theorem RSafeDF.forget_map (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    {R₀ R : RSafeRel 𝔸 S Mem Fml X}
    (hF : RSafeDF MR semR R₀ (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p)
    (hQ' : namesPostR Q₀ D ⊆ Q' D) (hS' : namesStopR S₀ D ⊆ Sp' D)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hmain : ∀ (D₁ s₁ : Finset 𝔸) (V₁ : RA.View 𝔸) (c₁ : Tree (thrSigF 𝔸 Fml S).R X)
      (p₁ : Part 𝔸 Mem Fml), D ⊆ D₁ → Supports (↑D₁ : Set 𝔸) c₁ → supp (𝔸 := 𝔸) V₁ ⊆ D₁ →
      supp p₁ ⊆ D₁ → R₀ (fun _ => Q₀) (fun _ => S₀) (D₁ ∪ s₁) V₁ c₁ p₁ → R Q' Sp' D₁ V₁ c₁ p₁)
    (hperm : ∀ σ : FinPerm 𝔸, (∀ a ∈ D, σ a = a) → ∀ (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸)
      (c₀ : Tree (thrSigF 𝔸 Fml S).R X) (p₀ : Part 𝔸 Mem Fml) (D₁ s₁ : Finset 𝔸)
      (V₁ : RA.View 𝔸) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀.map σ.toEmbedding = D₁ ∪ s₁ → σ • V₀ = V₁ → σ • c₀ = c₁ → σ • p₀ = p₁ → D ⊆ D₁ →
      Supports (↑D₁ : Set 𝔸) c₁ → supp (𝔸 := 𝔸) V₁ ⊆ D₁ → supp p₁ ⊆ D₁ →
      R₀ (fun _ => Q₀) (fun _ => S₀) D₀ V₀ c₀ p₀ → R Q' Sp' D₁ V₁ c₁ p₁)
    (hchild : ∀ Qf : Fml, supp (𝔸 := 𝔸) Qf ⊆ D → ∀ σ : FinPerm 𝔸, (∀ a ∈ D, σ a = a) →
      ∀ (D₀ : Finset 𝔸) (V₀ : RA.View 𝔸) (c₀ : Tree (thrSigF 𝔸 Fml S).R X)
        (p₀ : Part 𝔸 Mem Fml) (D₁ s₁ : Finset 𝔸) (V₁ : RA.View 𝔸)
        (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (p₁ : Part 𝔸 Mem Fml),
      D₀.map σ.toEmbedding = D₁ ∪ s₁ → σ • V₀ = V₁ → σ • c₀ = c₁ → σ • p₀ = p₁ → D ⊆ D₁ →
      Supports (↑D₁ : Set 𝔸) c₁ → supp (𝔸 := 𝔸) V₁ ⊆ D₁ → supp p₁ ⊆ D₁ →
      R₀ (fun _ => ∅) (stopPost semR Qf) D₀ V₀ c₀ p₀ →
      R (fun _ => ∅) (stopPost semR Qf) D₁ V₁ c₁ p₁) :
    RSafeDF MR semR R Q' Sp' D V c p :=
  RSafeDF.proof_forget_map hE hW1 hF hQ' hS' hc hV hp hmain hperm hchild

end ForgetMap

/-- **Forgetting names.**  Names that are not names of the tree, of the view, of the part or of the
postconditions can be forgotten, and at the end the names of the part are known. -/
theorem RSafeD.forget_names_via_map (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    {Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)} {S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)}
    {D s : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hs : RSafeD MR semR (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) :
    RSafeD MR semR (namesPostR Q₀) (namesStopR S₀) D V c p :=
  RSafeD.proof_forget_names_via_map hE hW1 hsem hQ hS hc hV hp hs

end RAV

end SSA
