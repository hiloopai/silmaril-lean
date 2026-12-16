module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHoles.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolHoles

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHoles.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- **A node other than `fork` and `stop`.**  The node alone is safe for `Q₁`, and the continuation is a
program with holes from each of its results.  It is `bind` after the tree of the node alone. -/
theorem HoledRev.node {ty : HoleTy 𝔸 W Fml H} {X : Type u} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {a : (thrSigF 𝔸 Fml S).Act}
    {K : (thrSigF 𝔸 Fml S).R a → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
    {Q₁ : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)} {sK : Finset 𝔸}
    (hQ₁ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₁ D₁ ⊆ Q₁ D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hsK : sK ⊆ D)
    (hK : ∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
      FunSupports (↑(sK ∪ s) : Set 𝔸) fun b => K b r)
    (ha : M.SafeDRev sem Q₁ (fun _ => ∅) D (Tree.op a) p)
    (hk : ∀ D' b p', D ⊆ D' →
      Supports (↑D' : Set 𝔸)
        (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (b, p') ∈ Q₁ D' → HoledRev M sem ty (K b) Q Sp D' p') :
    HoledRev M sem ty (fun r => Tree.node a fun b => K b r) Q Sp D p :=
  HoledRev.proof_node hQ₁ hSpm hsK hK ha hk

/-! ## Small facts -/

section Facts

variable {X Y A : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]

/-- `c ≤ c'` for a thread that may stop with a part of `Sp` gives `c ≤ c'` for one that may stop with
more. -/
theorem LeSRev.stop_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeSRev M sem Sp D c c' p)
    (hS : ∀ D, Sp D ⊆ Sp' D) : LeSRev M sem Sp' D c c' p :=
  LeSRev.proof_stop_mono h hS

end Facts

/-! ## Substitution -/

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-- **`Φ[r]` is safe**, for a filling `r` that has the types, whose support is known. -/
theorem HoledRev.safe (hr : Fill.HasRev M sem ty sr r) (h : HoledRev M sem ty Φ Q Sp D p)
    (hsr : sr ⊆ D) : M.SafeDRev sem Q Sp D (Φ r) p :=
  HoledRev.proof_safe hr h hsr

/-- **(P4), substitution into a program with holes.**  Let `r` and `r'` have the types of the holes, and
let `r k γ ≤ r' k γ` at each part of the precondition of each hole.  Then `Φ[r] ≤ Φ[r']` at each part where
`Φ` is safe at the types, for a thread that may stop with a part of `Sp`. -/
theorem HoledRev.le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (hle : Fill.LeRev M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeSRev M sem Sp D (Φ r) (Φ r') p :=
  HoledRev.proof_le hW hM hE hI hsem hr hr' hle h hsr

/-- **(P4), for `≃`.**  If `r` and `r'` have the types and `r k γ ≃ r' k γ` at each part of the precondition of
each hole, then `Φ[r] ≃ Φ[r']` at each part where `Φ` is safe at the types. -/
theorem HoledRev.equiv (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.HasRev M sem ty sr r) (hr' : Fill.HasRev M sem ty sr r')
    (heq : Fill.EquivRev M sem ty sr r r') (h : HoledRev M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    EquivSRev M sem Sp D (Φ r) (Φ r') p :=
  ⟨HoledRev.le hW hM hE hI hsem hr hr' (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).1) h hsr,
    HoledRev.le hW hM hE hI hsem hr' hr (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).2) h hsr⟩

end Subst

end Pool

end SSA
