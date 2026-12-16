module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafeForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PiSafeNames.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PiSafeForget

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PiSafeForget.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

variable {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

/-! ## One unfolding of safety is equivariant -/

section Smul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p p' : Part 𝔸 W Fml}

/-- One unfolding of safety along equations. -/
theorem SafeDFRev.cast {R : SafeRelD 𝔸 S W Fml X} (hF : M.SafeDFRev sem R Q Sp D c p) (hD : D = D')
    (hc : c = c') (hp : p = p') : M.SafeDFRev sem R Q Sp D' c' p' :=
  SafeDFRev.proof_cast hF hD hc hp

/-- One unfolding of safety is equivariant, if the relation on the continuations is.  The
postconditions of the permuted thread have the permuted parts of the postconditions. -/
theorem SafeDFRev.smul (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸) {R R' : SafeRelD 𝔸 S W Fml X}
    (hR : ∀ (Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) →
      R Q Sp D c p → R' Q' Sp' (D.map π.toEmbedding) (π • c) (π • p))
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hF : M.SafeDFRev sem R Q Sp D c p) :
    M.SafeDFRev sem R' Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  SafeDFRev.proof_smul hE hsem π hR hQ hSp hF

end Smul

/-! ## One unfolding of safety at a thread node, with names forgotten -/

/-- One unfolding of safety at a thread node, with names forgotten.  The continuations are in a
relation `R` that is equivariant, for a thread that knows `D` and `s`; with `s` forgotten they are
asked to be in `R'`, for the postconditions with the names of the part known.  Uses (W1). -/
theorem SafeDFRev.forget_thr (hW1 : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R R' : SafeRelD 𝔸 S W Fml X}
    (hsmul : ∀ (π : FinPerm 𝔸) (Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml))
      (Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
      (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding)) →
      (∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding)) →
      R Q Sp D c p → R Q' Sp' (D.map π.toEmbedding) (π • c) (π • p))
    (hR' : ∀ (Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml))
      (Q₀ : Set (X × Part 𝔸 W Fml)) (S₀ : Set (Part 𝔸 W Fml)) (D s : Finset 𝔸)
      (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml),
      (∀ D', namesPost Q₀ D' ⊆ Q' D') → (∀ D', namesStop S₀ D' ⊆ Sp' D') →
      Supports (↑D : Set 𝔸) Q₀ → Supports (↑D : Set 𝔸) S₀ → Supports (↑D : Set 𝔸) c →
      supp p ⊆ D → R (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p → R' Q' Sp' D c p)
    {Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ' : ∀ D', namesPost Q₀ D' ⊆ Q' D') (hS' : ∀ D', namesStop S₀ D' ⊆ Sp' D')
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ))
    (hp : supp p ⊆ D)
    (hF : M.SafeDFRev sem R (fun _ => Q₀) (fun _ => S₀) (D ∪ s)
      (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p) :
    M.SafeDFRev sem R' Q' Sp' D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p :=
  SafeDFRev.proof_forget_thr hW1 hsem hsmul hR' hQ' hS' hQ hS hc hp hF

/-! ## `π`-safety -/

variable {Ψ : SegPred M} {gen : (thrSigF 𝔸 Fml S).Act → Part 𝔸 W Fml → Prop}

section PiSmul

variable {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- `π`-safety is equivariant, for a predicate on segments and a predicate on generators that
are.  The postconditions of the permuted thread have the permuted parts of the postconditions. -/
theorem PiSafeRev.smul (hE : M.Equivariant) (hN : M.SegNames Ψ)
    (hgen : ∀ (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml),
      gen a p → gen (π • a) (π • p))
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (π : FinPerm 𝔸)
    (hQ : ∀ D₁ y, y ∈ Q D₁ → π • y ∈ Q' (D₁.map π.toEmbedding))
    (hSp : ∀ D₁ y, y ∈ Sp D₁ → π • y ∈ Sp' (D₁.map π.toEmbedding))
    (hs : M.PiSafeRev sem Ψ gen Q Sp D c p) :
    M.PiSafeRev sem Ψ gen Q' Sp' (D.map π.toEmbedding) (π • c) (π • p) :=
  PiSafeRev.proof_smul hE hN hgen hsem π hQ hSp hs

end PiSmul

/-- Names that are not names of the tree or of the part can be forgotten, and at the end the names
of the part are known.  Uses (W1). -/
theorem PiSafeRev.forget_names (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) (hN : M.SegNames Ψ)
    (hgen : ∀ (π : FinPerm 𝔸) (a : (thrSigF 𝔸 Fml S).Act) (p : Part 𝔸 W Fml),
      gen a p → gen (π • a) (π • p))
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Q₀ : Set (X × Part 𝔸 W Fml)} {S₀ : Set (Part 𝔸 W Fml)} {D s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hQ : Supports (↑D : Set 𝔸) Q₀) (hS : Supports (↑D : Set 𝔸) S₀)
    (hc : Supports (↑D : Set 𝔸) c) (hp : supp p ⊆ D)
    (hs : M.PiSafeRev sem Ψ gen (fun _ => Q₀) (fun _ => S₀) (D ∪ s) c p) :
    M.PiSafeRev sem Ψ gen (namesPost Q₀) (namesStop S₀) D c p :=
  PiSafeRev.proof_forget_names hE hW1 hN hgen hsem hQ hS hc hp hs

end Machine

end SSA
