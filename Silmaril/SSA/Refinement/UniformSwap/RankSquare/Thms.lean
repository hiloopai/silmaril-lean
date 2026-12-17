module

public import Silmaril.SSA.Refinement.UniformSwap.RankSquare.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankFeedback

/-!
# Feedback on well-founded tests of the body square

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

section Composition

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
  (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

include hW hM hE hI hsem

/-- Postcompose by a supported continuation at a single rank. -/
theorem rank_bind_left (k : Test.{u}) (cmp : RankAt M sem k D a b p)
    (ds : FunSupports (↑sd : Set 𝔸) d) (base : sd ⊆ D)
    (safe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind a d) p) :
    RankAt M sem k D (Tree.bind a d) (Tree.bind b d) p :=
  Proofs.compose_left hW hM hE hI hsem k cmp ds base safe

/-- Change a continuation at every admitted result. A mark may
precede the handoff, so the postcondition covers all smaller demands. -/
theorem rank_bind_right (k : Test.{u})
    (post : ∀ j U, sd ⊆ U → ∀ z r, (z, r) ∈ Q U → supp z ⊆ U →
      M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) U (d z) r ∧ RankAt M sem j U (d z) (e z) r)
    (mono : ∀ U V, U ⊆ V → Q U ⊆ Q V) (ds : FunSupports (↑sd : Set 𝔸) d) (base : sd ⊆ D)
    (head : M.SafeDRev sem Q (fun _ => ∅) D a p)
    (sa : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind a d) p)
    (sb : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind a e) p) :
    RankAt M sem k D (Tree.bind a d) (Tree.bind a e) p :=
  Proofs.compose_right hW hM hE hI hsem k (Sys.MarkRank.Proofs.within_of_all post k) mono ds base head sa sb

end Composition

variable {J₀ : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {x : A}
  (H : UnifHypRev M sem J₀ J' sd c c' τ) (test : RoundRank M sem J₀ sd c c' τ)
  {D : Finset 𝔸} {p : Part 𝔸 W Fml}

include H test

/-- Iterate the projected single-round comparison any finite number
of times. The source projects only its final result. -/
theorem ranked_rounds (n : ℕ) (k : Test.{u}) (env : sd ∪ supp x ⊆ D) (mem : (x, p) ∈ J₀ D) :
    RankAt M sem k D (Tree.bind (Tree.rounds c n x) (Tree.rmap τ)) (Tree.rounds c' n (τ x)) p :=
  Proofs.ranked_rounds H test n k (Finset.union_subset_iff.mp env).1
    (supports_ret_selfD16 (supports_iff_supp.mpr (Finset.union_subset_iff.mp env).2)) mem

/-- Well-founded mark demands compose through unrestricted feedback.
The invariant can depend on known names. No atom retention,
branching, termination or scheduling bound is required. -/
theorem ranked_loop (k : Test.{u}) (env : sd ∪ supp x ⊆ D) (mem : (x, p) ∈ J₀ D) :
    RankAt M sem k D (Tree.dagger c x) (Tree.dagger c' (τ x)) p :=
  Proofs.ranked_loop H test k env mem

/-- Construct a single infinitely marked run from the strengthened
single-round comparison. -/
theorem infs_of_roundRank {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {o : Option Fml} {q : E.Q} (env : sd ∪ supp x ⊆ D) (mem : (x, p) ∈ J₀ D)
    (st : Start E D T t p o q) (fit : Fits sem (Cfg.one T t (Tree.dagger c x) p o) (E.part q))
    (yes : Infs M sem E D (Cfg.one T t (Tree.dagger c x) p o) q) :
    Infs M sem E D (Cfg.one T t (Tree.dagger c' (τ x)) p o) q :=
  Sys.MarkRank.inf_iff.mpr fun k =>
    ranked_loop H test k env mem E T t o q st fit (Sys.MarkRank.inf_iff.mp yes k)

end SSA.Pool.UniformSwap
