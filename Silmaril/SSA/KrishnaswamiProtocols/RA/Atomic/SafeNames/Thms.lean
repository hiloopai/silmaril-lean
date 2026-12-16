module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Defs
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/SafeNames.lean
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

/-! ## The laws, for a family of clauses -/

section Laws

variable {E : XFam 𝔸 S Mem Fml}

/-- A tree that is old, permuted, is old. -/
theorem XOld.smul_inv {c : Tree (thrSigF 𝔸 Fml S).R X} (ho : XOld E c) (π : FinPerm 𝔸) :
    XOld E (π⁻¹ • c) :=
  XOld.proof_smul_inv ho π

section Smul

variable {Q Q' : RPostQ 𝔸 Mem Fml X} {Sp Sp' : RPostS 𝔸 Mem Fml} {D D' : Finset 𝔸}
  {V V' : RA.View 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 Mem Fml}

/-- RA-safety with clauses along equations. -/
theorem RSafeX.cast (hs : RSafeX MR semR E Q Sp D V c p) (hD : D = D') (hV : V = V')
    (hc : c = c') (hp : p = p') : RSafeX MR semR E Q Sp D' V' c' p' :=
  RSafeX.proof_cast hs hD hV hc hp

/-- RA-safety with clauses is equivariant, for an equivariant family. -/
theorem RSafeX.smul (hE : MR.Equivariant) (hEq : XFam.Equiv E)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : RSafeX MR semR E Q Sp D V c p) :
    RSafeX MR semR E Q' Sp' (D.map π.toEmbedding) (π • V) (π • c) (π • p) :=
  RSafeX.proof_smul hE hEq hsem π hQ hSp hs

end Smul

section Names

variable {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸} {V : RA.View 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}

/-- **The law of known names**, for a family whose clauses have the names of the part at their
exits.  If the names of the part are known at the start, they are known at the end, for any
postconditions. -/
theorem RSafeX.names (hW1 : NomSepAlg.W1 𝔸 Mem) (hN : XFam.Names E)
    (hs : RSafeX MR semR E Q Sp D V c p) (hp : supp p ⊆ D) :
    RSafeX MR semR E (fun D => {y | y ∈ Q D ∧ supp y.2.2 ⊆ D})
      (fun D => {y | y ∈ Sp D ∧ supp y.2 ⊆ D}) D V c p :=
  RSafeX.proof_names hW1 hN hs hp

end Names

/-- **Forgetting names**, for an equivariant family whose clauses can forget names.  Names that are
not names of the tree, of the view, of the part or of the postconditions can be forgotten, and at
the end the names of the part are known. -/
theorem RSafeX.forget_names (hE : MR.Equivariant) (hW1 : NomSepAlg.W1 𝔸 Mem)
    (hEq : XFam.Equiv E) (hFg : XFam.Forget E)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : Part 𝔸 Mem Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    {Q₀ : Set (X × RA.View 𝔸 × Part 𝔸 Mem Fml)} {S₀ : Set (RA.View 𝔸 × Part 𝔸 Mem Fml)}
    {D s : Finset 𝔸} {V : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 Mem Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hV : supp (𝔸 := 𝔸) V ⊆ D) (hp : supp p ⊆ D)
    (hs : RSafeX MR semR E (fun _ => Q₀) (fun _ => S₀) (D ∪ s) V c p) :
    RSafeX MR semR E (namesPostR Q₀) (namesStopR S₀) D V c p :=
  RSafeX.proof_forget_names hE hW1 hEq hFg hsem hQ hS hc hV hp hs

end Laws

end RAV

end SSA
