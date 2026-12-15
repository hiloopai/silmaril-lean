module

public import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolHoles

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolHoles.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- A path with infinitely many holes one after the other, whose fillings exit at once, is `⊥`:
a loop whose rounds do nothing is `⊥`. -/
theorem Tree.dagger_silent {Act : Type u} {R : Act → Type u} {X Y : Type u}
    {c : X → Tree R (Y ⊕ X)} {next : X → X} (h : ∀ x, c x = Tree.ret (Sum.inr (next x)))
    (x : X) : Tree.dagger c x = ⊥ :=
  Tree.proof_dagger_silent h x

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- **A node other than `fork` and `stop`.**  The node alone is safe for `Q₁`, and the continuation is a
program with holes from each of its results.  It is `bind` after the tree of the node alone. -/
theorem Holed.node {ty : HoleTy 𝔸 W Fml H} {X : Type u} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {a : (thrSigF 𝔸 Fml S).Act}
    {K : (thrSigF 𝔸 Fml S).R a → Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
    {Q₁ : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)} {sK : Finset 𝔸}
    (hQ₁ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q₁ D₁ ⊆ Q₁ D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    (hsK : sK ⊆ D)
    (hK : ∀ (s : Finset 𝔸) (r : Fill 𝔸 S Fml H), Fill.Supports s r →
      FunSupports (↑(sK ∪ s) : Set 𝔸) fun b => K b r)
    (ha : M.SafeD sem Q₁ (fun _ => ∅) D (Tree.op a) p)
    (hk : ∀ D' b p', D ⊆ D' →
      Supports (↑D' : Set 𝔸)
        (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (b, p') ∈ Q₁ D' → Holed M sem ty (K b) Q Sp D' p') :
    Holed M sem ty (fun r => Tree.node a fun b => K b r) Q Sp D p :=
  Holed.proof_node hQ₁ hSpm hsK hK ha hk

/-! ## Small facts -/

section Facts

variable {X Y A : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 A]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 Y] [Nominal 𝔸 A] in
/-- The postcondition of a round, with any exit. -/
theorem sumPost_subset_univ {Q : Set (Y × Part 𝔸 W Fml)} {J : Set (A × Part 𝔸 W Fml)} :
    sumPost Q J ⊆ sumPost Set.univ J :=
  proof_sumPost_subset_univ

omit [Infinite 𝔸] in
/-- A node is supported by the names that support its action and its continuation. -/
theorem supports_node_fun {a : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X} {D sd : Finset 𝔸}
    (ha : Supports (↑D : Set 𝔸) a) (hκ : FunSupports (↑sd : Set 𝔸) κ) (hsd : sd ⊆ D) :
    Supports (↑D : Set 𝔸) (Tree.node a κ) :=
  proof_supports_node_fun ha hκ hsd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- What is shown for a thread that may stop with a part of `Sp` is shown for one that may stop
with more. -/
theorem ShowsLeS.stop_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : ShowsLeS M sem Sp D c c' p)
    (hS : ∀ D, Sp D ⊆ Sp' D) : ShowsLeS M sem Sp' D c c' p :=
  ShowsLeS.proof_stop_mono h hS

/-- `c ≤ c'` for a thread that may stop with a part of `Sp` gives `c ≤ c'` for one that may stop with
more. -/
theorem LeS.stop_mono {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (h : LeS M sem Sp D c c' p)
    (hS : ∀ D, Sp D ⊆ Sp' D) : LeS M sem Sp' D c c' p :=
  LeS.proof_stop_mono h hS

end Facts

/-! ## Substitution -/

section Subst

variable {ty : HoleTy 𝔸 W Fml H} {sr : Finset 𝔸} {r r' : Fill 𝔸 S Fml H} {X : Type u}
  [Nominal 𝔸 X] {Φ : Fill 𝔸 S Fml H → Tree (thrSigF 𝔸 Fml S).R X}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

/-- **`Φ[r]` is safe**, for a filling `r` that has the types, whose support is known. -/
theorem Holed.safe (hr : Fill.Has M sem ty sr r) (h : Holed M sem ty Φ Q Sp D p)
    (hsr : sr ⊆ D) : M.SafeD sem Q Sp D (Φ r) p :=
  Holed.proof_safe hr h hsr

/-- **(P4), substitution into a program with holes.**  Let `r` and `r'` have the types of the holes, and
let `r k γ ≤ r' k γ` at each part of the precondition of each hole.  Then `Φ[r] ≤ Φ[r']` at each part where
`Φ` is safe at the types, for a thread that may stop with a part of `Sp`. -/
theorem Holed.le (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.Has M sem ty sr r) (hr' : Fill.Has M sem ty sr r')
    (hle : Fill.Le M sem ty sr r r') (h : Holed M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    LeS M sem Sp D (Φ r) (Φ r') p :=
  Holed.proof_le hW hM hE hI hsem hr hr' hle h hsr

/-- **(P4), for `≃`.**  If `r` and `r'` have the types and `r k γ ≃ r' k γ` at each part of the precondition of
each hole, then `Φ[r] ≃ Φ[r']` at each part where `Φ` is safe at the types. -/
theorem Holed.equiv (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.Has M sem ty sr r) (hr' : Fill.Has M sem ty sr r')
    (heq : Fill.Equiv M sem ty sr r r') (h : Holed M sem ty Φ Q Sp D p) (hsr : sr ⊆ D) :
    EquivS M sem Sp D (Φ r) (Φ r') p :=
  ⟨Holed.le hW hM hE hI hsem hr hr' (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).1) h hsr,
    Holed.le hW hM hE hI hsem hr' hr (fun k γ D p h1 h2 h3 h4 => (heq k γ D p h1 h2 h3 h4).2) h hsr⟩

end Subst

end Pool

end SSA
