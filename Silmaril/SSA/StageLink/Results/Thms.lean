module

public import Silmaril.SSA.StageLink.Defs
public import Silmaril.SSA.StageLink.Batches.Thms
import Silmaril.Proofs.SSA.StageLink.Results

/-! Reading the results of a stage in Neel Krishnaswami's loop model.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

variable {G : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J₀ : Set (A × Part 𝔸 W Fml)} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {τ : A → A'} {z : Y ⊕ A} {z' : Y ⊕ A'} {p : Part 𝔸 W Fml}
  {u : Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- Existentially reserving names removes exactly the part-support
condition of `namesPost`. No bound on the hidden state is needed. -/
theorem Jr.namesPost_iff :
    Jr G (Machine.namesPost J₀) z p ↔ (z, p) ∈ sumPost Set.univ J₀ :=
  Proofs.Jr.namesPost_iff

/-- The good results satisfy the forward simulation’s `jEq` field. -/
theorem Jr.smul (hJ : Supports (↑G : Set 𝔸) J₀) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a)
    (h : Jr G (Machine.namesPost J₀) z p) :
    Jr G (Machine.namesPost J₀) (π • z) (π • p) :=
  Proofs.Jr.smul hJ π hπ h

/-- For an invariant of the form `namesPost J₀`, support of `J₀` is
necessary as well as sufficient for `FwdHyp.jEq`. -/
theorem Jr.smul_iff :
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ (z : Y ⊕ A) p,
      Jr G (Machine.namesPost J₀) z p → Jr G (Machine.namesPost J₀) (π • z) (π • p)) ↔
    Supports (↑G : Set 𝔸) J₀ :=
  Proofs.Jr.smul_iff

omit [Nominal 𝔸 A] in
/-- `Rs` is the least relation satisfying the result clause of `FwdHyp`, for any invariant. -/
theorem Rs.le_iff (R : (Y ⊕ A') → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    (∀ z' p u, Rs G J c τ z' p u → R z' p u) ↔
      ∀ z p (π : FinPerm 𝔸), Jr G J z p →
        (∀ a ∈ G ∪ supp (𝔸 := 𝔸) (Sum.map id τ z) ∪ supp (𝔸 := 𝔸) p, π a = a) →
        R (Sum.map id τ z) p (π • Tree.go c z) :=
  Proofs.Rs.le_iff R

omit [Nominal 𝔸 A] in
/-- Every exit is allowed and its continuation is exactly `ret y`, even without
equivariance of the body, invariant or feedback map. -/
theorem Rs.inl_iff (y : Y) : Rs G J c τ (.inl y) p u ↔ u = Tree.ret y :=
  Proofs.Rs.inl_iff y

omit [Infinite 𝔸] in
/-- Reading feedback and preserving exits commutes with permutations fixing `G`. -/
theorem read_supported (ht : FunSupports (↑G : Set 𝔸) τ) :
    FunSupports (↑G : Set 𝔸) (Sum.map (id : Y → Y) τ) :=
  Proofs.read_supported ht

/-- Absorb the permitted renaming into the hidden result. The public result,
part and continuation stay literally equal. -/
theorem Rs.iff_exact (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) :
    Rs G (Machine.namesPost J₀) c τ z' p u ↔
      ∃ z, Jr G (Machine.namesPost J₀) z p ∧ Sum.map id τ z = z' ∧ u = Tree.go c z :=
  Proofs.Rs.iff_exact hc ht hJ

/-- Feedback resumes precisely the loops at invariant preimages of the read state. -/
theorem Rs.inr_iff (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) (a' : A') :
    Rs G (Machine.namesPost J₀) c τ (.inr a') p u ↔
      ∃ a, (a, p) ∈ J₀ ∧ τ a = a' ∧ u = Tree.dagger c a :=
  Proofs.Rs.inr_iff hc ht hJ a'

/-- Equivariance required by the lazy environment, including a moving part. -/
theorem Rs.smul (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a)
    (h : Rs G (Machine.namesPost J₀) c τ z' p u) :
    Rs G (Machine.namesPost J₀) c τ (π • z') (π • p) (π • u) :=
  Proofs.Rs.smul hc ht hJ π hπ h

omit [Nominal 𝔸 A] in
/-- The same resumption relation works for every positive batch of rounds. -/
theorem Rs.rounds {n : ℕ} (hn : 0 < n) :
    Rs G J (Tree.rounds c n) τ = Rs G J c τ :=
  Proofs.Rs.rounds hn

end SSA.Pool.StageLink
