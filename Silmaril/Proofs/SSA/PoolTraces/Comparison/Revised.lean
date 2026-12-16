module

public import Silmaril.SSA.PoolTraces.Comparison.Revised.Defs

/-! New transport via pinned observations and revised safety of the iterations.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnif.lean` at
`80af2fe13a635dcfe2aaed09ec869b06abf3b19f`,
`lean/SSA/Thread/PoolUnif2.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/ssa/guides/ssa-pool-comparison.md`. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem LeRev.proof_toPinned {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸}
    {u v : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : LeRev M sem D u v p) : Le M sem D u v p :=
  ⟨h.safe.toPinned, h.safe'.toPinned, h.shows⟩

theorem UnifHypRev.proof_toPinned (H : UnifHypRev M sem J J' sd c c' τ) :
    UnifHyp M sem J J' sd c c' τ :=
  ⟨H.hW, H.hM, H.hE, H.hI, H.hsem, H.hJ, H.hJ', H.hcs, H.hcs', H.hτs,
    fun D a p h1 h2 h3 => (H.hc D a p h1 h2 h3).toPinned,
    fun D b p h1 h2 h3 => (H.hc' D b p h1 h2 h3).toPinned, H.hτJ⟩

theorem UnifHypRev.proof_safe_rmap (H : UnifHypRev M sem J J' sd c c' τ) {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ht : M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.bind t (Tree.rmap τ)) p := by
  refine Machine.SafeDRev.bind (funSupports_rmap H.hτs) hsd ht fun D' x p' hD hx hxm => ?_
  cases x with
  | inl y =>
    exact Machine.safeD_retRev (Machine.supports_ret_inl.2 (Machine.supports_ret_inl.1 hx)) trivial
  | inr a₁ =>
    exact Machine.safeD_retRev (Machine.supports_ret_inr.2 (supports_ret_image H.hτs (hsd.trans hD)
      (Machine.supports_ret_inr.1 hx))) (H.hτJ D' a₁ p' hxm)

theorem UnifHypRev.proof_safe_rounds_rmap (H : UnifHypRev M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  H.proof_safe_rmap hsd (safeD_roundsRev H.hcs H.hc n hsd ha hm)

theorem UnifHypRev.proof_safe_rounds' (H : UnifHypRev M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.rounds c' n (τ a)) p :=
  safeD_roundsRev H.hcs' H.hc' n hsd (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)

theorem LeRev.proof_rounds_unif (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p := by
  have h1 := H.proof_safe_rounds_rmap n hsd ha hm
  have h2 := H.proof_safe_rounds' n hsd ha hm
  have h := Le.rounds_unif H.proof_toPinned (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).proof_toPinned) n hsd ha hm
  exact ⟨h1.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    h2.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl), h.shows⟩

theorem LeRev.proof_rounds_unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p := by
  have h1 := H.proof_safe_rounds_rmap n hsd ha hm
  have h2 := H.proof_safe_rounds' n hsd ha hm
  have h := Le.rounds_unif' H.proof_toPinned (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).proof_toPinned) n hsd ha hm
  exact ⟨h2.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl),
    h1.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl), h.shows⟩

theorem proof_showsFin_unifRev (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  showsFin_unif H.proof_toPinned (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).proof_toPinned) hsd ha hm

theorem proof_showsFin_unifRev' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  showsFin_unif' H.proof_toPinned (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).proof_toPinned) hsd ha hm

theorem proof_showsFin_unif_equivRev (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      EquivRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p ∧
      ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  ⟨proof_showsFin_unifRev H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    proof_showsFin_unifRev' H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

theorem LeRev.proof_unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  have h1 := Machine.SafeDRev.dagger H.hcs H.hc hsd ha hm
  have h2 := Machine.SafeDRev.dagger H.hcs' H.hc' hsd
    (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)
  have h := Le.unif' H.proof_toPinned (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).proof_toPinned) hsd ha hm
  exact ⟨h2, h1, h.shows⟩

variable {J₀ : Set (A × Part 𝔸 W Fml)}

theorem LeRev.proof_unif (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    LeRev M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have h1 := Machine.SafeDRev.dagger H.hcs H.hc hsd ha hm
  have h2 := Machine.SafeDRev.dagger H.hcs' H.hc' hsd
    (supports_ret_image H.hτs hsd ha) (H.hτJ D a p hm)
  have h := Le.unif H.proof_toPinned hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).proof_toPinned) hsd ha hm
  exact ⟨h1, h2, h.shows⟩

theorem EquivRev.proof_unif (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      EquivRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    EquivRev M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  ⟨LeRev.proof_unif H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    LeRev.proof_unif' H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Pool

end SSA
