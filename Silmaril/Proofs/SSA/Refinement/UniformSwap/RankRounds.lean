module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankCompose

/-!
# Preserving tests through finite iteration

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.14 and
ghost code at `4173ea21042244647d00d42c434f76529d35dc65`.
See `NOTICES/KrishnaswamiSSA`.
The induction follows his `Thread/PoolUnifR.lean` on finite rounds.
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

namespace Proofs

open Sys.MarkRank.Proofs

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {p g : Part 𝔸 W Fml}
  {a b : Tree (thrSigF 𝔸 Fml S).R Z} {d e : Z → Tree (thrSigF 𝔸 Fml S).R Y}

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
  (hE : M.Equivariant) (hI : M.NoInvent) (hsem : ∀ (π : FinPerm 𝔸) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))
variable {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}

variable {J₀ : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {x : A}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem rank_refl (k : Test.{u}) : RankAt M sem k D a a p := fun _ _ _ _ _ _ _ _ h => h

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem rank_trans {v : Tree (thrSigF 𝔸 Fml S).R Z} (k : Test.{u})
    (h : RankAt M sem k D a b p) (h' : RankAt M sem k D b v p) : RankAt M sem k D a v p :=
  fun E _ T t o q st fit pass =>
    h' E T t o q st (fits_one_iff.mp fit) (h E T t o q st fit pass)

theorem safe_univ (h : M.SafeDRev sem Q (fun _ => ∅) D a p) : RunsSafe M sem D a p :=
  h.conseq (fun _ _ _ => trivial) (fun _ => subset_rfl)

abbrev RetSupp (S : ActSig.{u}) [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] (Fml : Type u) [Nominal 𝔸 Fml] (D : Finset 𝔸) (x : Z) :=
  Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R Z)

theorem ret_names {x : Z} (h : RetSupp S Fml D x) : supp x ⊆ D :=
  supp_subset fun π f => Tree.ret_inj ((Tree.smul_ret π x).symm.trans (h π f))

variable (H : UnifHypRev M sem J₀ J' sd c c' τ)

include H

theorem ranked_rounds (test : RoundRank M sem J₀ sd c c' τ) (n : ℕ) (k : Test.{u})
    (base : sd ⊆ D) (sx : RetSupp S Fml D x) (mem : (x, p) ∈ J₀ D) :
    RankAt M sem k D (Tree.bind (Tree.rounds c n x) (Tree.rmap τ)) (Tree.rounds c' n (τ x)) p := by
  induction n generalizing D x p k with
  | zero =>
    have e : Tree.bind (Tree.rounds c 0 x) (Tree.rmap τ) = Tree.rounds c' 0 (τ x) := Tree.ret_bind _ _
    rw [e]
    exact rank_refl k
  | succ n ih =>
    let d := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) fun a => Tree.bind (Tree.rounds c n a) (Tree.rmap τ)
    let e := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) fun a => Tree.rounds c' n (τ a)
    let f := Sum.elim (fun y : Y => Tree.ret (Sum.inl y)) (Tree.rounds c' n)
    have ds : FunSupports (↑sd : Set 𝔸) d :=
      funSupports_round' (by simpa using (funSupports_rounds H.hcs n).bind (funSupports_rmap (Y := Y) H.hτs))
    have fs : FunSupports (↑sd : Set 𝔸) f := funSupports_round (funSupports_rounds H.hcs' n)
    have post : ∀ j, RankPost M sem sd (fun D => sumPost Set.univ (J₀ D)) d e j := by
      intro j U base' z r hz sup
      have hs : RetSupp S Fml U z := supports_ret_selfD16 (supports_iff_supp.mpr sup)
      cases z with
      | inl y =>
        exact ⟨Machine.safeD_retRev (Machine.supports_ret_inl.mpr (Machine.supports_ret_inl.mp hs)) trivial,
          rank_refl j⟩
      | inr a =>
        have sa := Machine.supports_ret_inr.mp hs
        exact ⟨safe_univ (H.safe_rmap base' (safeD_roundsRev H.hcs H.hc n base' sa hz)), ih j base' sa hz⟩
    have head := H.hc D x p base sx mem
    have left : RunsSafe M sem D (Tree.bind (c x) d) p := by
      apply Machine.SafeDRev.bind ds base head
      exact fun U z r sub h m => (post k U (base.trans sub) z r m (ret_names h)).1
    have mid : RunsSafe M sem D (Tree.bind (Tree.bind (c x) (Tree.rmap τ)) f) p := by
      apply Machine.SafeDRev.bind fs base (H.safe_rmap base head)
      rintro U (y | a) r sub hs hx
      · exact Machine.safeD_retRev hs trivial
      · exact safe_univ (safeD_roundsRev H.hcs' H.hc' n (base.trans sub) (Machine.supports_ret_inr.mp hs) hx)
    have r := compose_left H.hW H.hM H.hE H.hI H.hsem k
      (test k D x p (Finset.union_subset base (ret_names sx)) mem) fs base mid
    unfold f at mid r
    rw [Tree.rmap_bind] at mid r
    have l := compose_right H.hW H.hM H.hE H.hI H.hsem k (within_of_all post k)
      (sumPost_mono H.hJ) ds base head left mid
    rw [Tree.rounds_succ_rmap]
    exact rank_trans k l r

end Proofs

end SSA.Pool.UniformSwap
