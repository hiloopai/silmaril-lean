module

public import Silmaril.SSA.Refinement.UniformSwap.RankReverse.Thms
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankRounds

/-!
# Uniformity for well-founded observer tests

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}
  {sd D : Finset 𝔸} {x : A} {p : Part 𝔸 W Fml} {M : Machine 𝔸 S W}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

namespace Proofs

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem no_stop {a b : Tree (thrSigF 𝔸 Fml S).R Z} {k : Test.{u}}
    (cmp : Demand M sem (fun _ => ∅) k D a b p) : RankAt M sem k D a b p :=
  fun E _ T t o q st => cmp E T t o q st (stopOk_empty _)

private theorem weaken_exit {a : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (h : M.SafeDRev sem (fun U => sumPost (Q U) (J U)) (fun _ => ∅) D a p) :
    M.SafeDRev sem (fun U => sumPost Set.univ (J U)) (fun _ => ∅) D a p :=
  h.conseq (fun _ _ m => by rename_i w; cases w with
    | mk y r => cases y with
      | inl _ => exact trivial
      | inr _ => exact m) (fun _ => subset_rfl)

include hW hM hE hI hsem

theorem mark_feedback (mj : Monotone J) (mj' : Monotone J')
    (cs : FunSupports (↑sd : Set 𝔸) c) (cs' : FunSupports (↑sd : Set 𝔸) c')
    (ts : FunSupports (↑sd : Set 𝔸) τ) (ok : ∀ U z r, (z, r) ∈ J U → (τ z, r) ∈ J' U)
    (safe : ∀ U z r, sd ⊆ U → RetSupp S Fml U z → (z, r) ∈ J U →
      M.SafeDRev sem (fun V => sumPost (Q V) (J V)) (fun _ => ∅) U (c z) r)
    (safe' : ∀ U z r, sd ⊆ U → RetSupp S Fml U z → (z, r) ∈ J' U →
      M.SafeDRev sem (fun V => sumPost (Q V) (J' V)) (fun _ => ∅) U (c' z) r)
    (sq : ∀ U z r, sd ⊆ U → RetSupp S Fml U z → (z, r) ∈ J U →
      MarkEq M sem (fun V => sumPost (Q V) (J' V)) (fun _ => ∅) U
        (Tree.bind (c z) (Tree.rmap τ)) (c' (τ z)) r)
    (base : sd ⊆ D) (sx : RetSupp S Fml D x) (mem : (x, p) ∈ J D) :
    MarkEq M sem Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger c' (τ x)) p := by
  have H : UnifHypRev M sem J J' sd c c' τ :=
    ⟨hW, hM, hE, hI, hsem, fun _ _ sub => mj sub, fun _ _ sub => mj' sub, cs, cs', ts,
      fun U z r sub h m => weaken_exit (safe U z r sub h m),
      fun U z r sub h m => weaken_exit (safe' U z r sub h m), ok⟩
  have body U z r (h : sd ∪ supp z ⊆ U) (m : (z, r) ∈ J U) :=
    sq U z r (Finset.union_subset_iff.mp h).1
      (supports_ret_selfD16 (supports_iff_supp.mpr (Finset.union_subset_iff.mp h).2)) m
  have f : RoundRank M sem J sd c c' τ := fun k U z r h m =>
    no_stop ((body U z r h m).forward U (Finset.Subset.refl _) k)
  have b : RoundBack M sem J sd c c' τ := fun k U z r h m =>
    no_stop ((body U z r h m).backward U (Finset.Subset.refl _) k)
  have names := Finset.union_subset base (ret_names sx)
  refine ⟨Machine.SafeDRev.dagger cs safe base sx mem,
    Machine.SafeDRev.dagger cs' safe' base (supports_ret_image ts base sx) (ok _ _ _ mem), ?_, ?_⟩
  · intro U sub k E act T t o q st _
    exact ranked_loop H f k (names.trans sub) (mj sub mem) E T t o q st
  · intro U sub k E act T t o q st _
    exact ranked_loop_back H b k (names.trans sub) (mj sub mem) E T t o q st

theorem mark_dagger {b : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    (mj : Monotone J) (cs : FunSupports (↑sd : Set 𝔸) c) (bs : FunSupports (↑sd : Set 𝔸) b)
    (same : ∀ U z r, sd ⊆ U → RetSupp S Fml U z → (z, r) ∈ J U →
      MarkEq M sem (fun V => sumPost (Q V) (J V)) (fun _ => ∅) U (c z) (b z) r)
    (base : sd ⊆ D) (sx : RetSupp S Fml D x) (mem : (x, p) ∈ J D) :
    MarkEq M sem Q (fun _ => ∅) D (Tree.dagger c x) (Tree.dagger b x) p := by
  refine mark_feedback (τ := id) hW hM hE hI hsem mj mj cs bs (fun _ _ _ => rfl)
    (fun _ _ _ h => h) (fun U z r h n m => (same U z r h n m).safe)
    (fun U z r h n m => (same U z r h n m).safe') ?_ base sx mem
  intro U z r sub names entry
  rw [Tree.bind_rmap_id]
  exact same U z r sub names entry

end Proofs

end SSA.Pool.UniformSwap
