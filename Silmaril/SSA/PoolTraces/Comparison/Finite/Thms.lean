module

public import Silmaril.SSA.PoolTraces.Comparison.Finite.Defs
import Silmaril.Proofs.SSA.PoolTraces.Comparison.Finite

/-! Either direction of finite pool uniformity permits name loss.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnif.lean` at
`80af2fe13a635dcfe2aaed09ec869b06abf3b19f`. See `docs/projects/ssa-pool-comparison.md`. -/

public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y Z V : Type u}

/-- A tree with `τ` at its states, and then a tree at each result. -/
theorem rmap_bind (τ : X → Z) (t : Tree R (Y ⊕ X)) (f : Y → Tree R V) (k : Z → Tree R V) :
    bind (bind t (rmap τ)) (Sum.elim f k) = bind t (Sum.elim f fun x => k (τ x)) :=
  proof_rmap_bind τ t f k

/-- With the identity at the states, the tree. -/
theorem bind_rmap_id (t : Tree R (Y ⊕ X)) : bind t (rmap id) = t :=
  proof_bind_rmap_id t

/-- A round and then `n` rounds, with `τ` at the states after them. -/
theorem rounds_succ_rmap (c : X → Tree R (Y ⊕ X)) (τ : X → Z) (n : ℕ) (x : X) :
    bind (rounds c (n + 1) x) (rmap τ) =
      bind (c x) (Sum.elim (fun y => ret (Sum.inl y)) fun x₁ => bind (rounds c n x₁) (rmap τ)) :=
  proof_rounds_succ_rmap c τ n x

end Tree

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
/-- The image of a state has the names of the state, and those of `τ`. -/
theorem supports_ret_image {sd D : Finset 𝔸} {τ : A → A'} (hτ : FunSupports (↑sd : Set 𝔸) τ)
    (hsd : sd ⊆ D) {a : A}
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) :
    Supports (↑D : Set 𝔸) (Tree.ret (τ a) : Tree (thrSigF 𝔸 Fml S).R A') :=
  proof_supports_ret_image hτ hsd ha

omit [Infinite 𝔸] in
/-- The results with `τ` at a state are supported by what supports `τ`. -/
theorem funSupports_rmap {s : Set 𝔸} {τ : A → A'} (hτ : FunSupports s τ) :
    FunSupports s (Tree.rmap τ : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) :=
  proof_funSupports_rmap hτ

omit [Infinite 𝔸] in
/-- The rest of a round: an exit of the loop, or the tree `k` at the next state, which may have
another type. -/
theorem funSupports_round' {s : Set 𝔸} {k : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
    (hk : FunSupports s k) :
    FunSupports s (Sum.elim (fun y : Y => (Tree.ret (Sum.inl y) :
      Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A'))) k) :=
  proof_funSupports_round' hk

section Rounds

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHyp.mono (H : UnifHyp M sem J J' sd c c' τ) {sd' : Finset 𝔸} (h : sd ⊆ sd') :
    UnifHyp M sem J J' sd' c c' τ :=
  UnifHyp.proof_mono H h

/-- A tree that is safe for `J` at the states after it, with `τ` at those states, is safe for `J'` after
them. -/
theorem UnifHyp.safe_rmap (H : UnifHyp M sem J J' sd c c' τ) {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ht : M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p) :
    M.SafeD sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.bind t (Tree.rmap τ)) p :=
  UnifHyp.proof_safe_rmap H hsd ht

/-- `n` rounds of `c`, with `τ` at the states after them, are safe, for `J'` after them. -/
theorem UnifHyp.safe_rounds_rmap (H : UnifHyp M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeD sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  UnifHyp.proof_safe_rounds_rmap H n hsd ha hm

/-- `n` rounds of `c'` from the image of a state of `J` are safe, for `J'` after them. -/
theorem UnifHyp.safe_rounds' (H : UnifHyp M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeD sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.rounds c' n (τ a)) p :=
  UnifHyp.proof_safe_rounds' H n hsd ha hm

/-- **The rounds, one way.**  If a round of `c` with `τ` after is below a round of `c'` from the image of
the state, at each part of `J`, then so are `n` rounds. -/
theorem Le.rounds_unif (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p :=
  Le.proof_rounds_unif H hle n hsd ha hm

/-- **The rounds, the other way.**  If a round of `c'` from the image of the state is below a round of `c`
with `τ` after, at each part of `J`, then so are `n` rounds. -/
theorem Le.rounds_unif' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  Le.proof_rounds_unif' H hle n hsd ha hm

/-- **`n` rounds of `c`, and then the loop of `c'` from the image of the state, are below the loop of `c'`
from the image of the first state.** -/
theorem Le.unif_cutOff (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a) (Tree.dagger c' (τ a)) p :=
  Le.proof_unif_cutOff H hle n hsd ha hm

/-- **Uniformity, the finite runs, one way.**  Let a round of `c` with `τ` after be below a round of `c'`
from the image of the state, at each part of `J`.  Then what the pool of `c† a` shows by a finite run,
the pool of `c'† (τ a)` shows, at each part of `J`: the clauses `ends` and `covers` of `c† a ≤ c'† (τ a)`. -/
theorem showsFin_unif (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  proof_showsFin_unif H hle hsd ha hm

end Rounds

section CutBot

variable {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- A tree that goes on with the loop cut off at `⊥`, and is not `⊥`, has the root of the tree that
goes on with the loop. -/
theorem head_botCut {u v : Tree (thrSigF 𝔸 Fml S).R Y} (h : BotCut c u v) (hu : u ≠ ⊥) :
    Head (BotCut c) Eq u v :=
  proof_head_botCut h hu

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 Y] in
/-- Two labels of moves with the same value are the same. -/
theorem lrel_eq {l l' : MvLbl 𝔸 W Fml Y} (h : LRel Eq l l') : l' = l :=
  proof_lrel_eq h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- Two pools with the same parts and the same results, one of which has no thread, are the same. -/
theorem PRel.eq_of_empty_eq
    {Rt : Tree (thrSigF 𝔸 Fml S).R Y → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {σ τ : Cfg 𝔸 S W Fml Y} (h : PRel Rt Eq σ τ) (he : σ.pool.dom = ∅) : τ = σ :=
  PRel.proof_eq_of_empty_eq h he

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **A finite run of a pool whose loops are cut off at `⊥` is a run of the pool of the loops**: to the
same names and the same state of the environment, and to a pool that again is the pool of the run
but for the loops that are cut off. -/
theorem botCut_reach {E : Env 𝔸 W Fml Y} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach u u') :
    ∀ σ : Cfg 𝔸 S W Fml Y, PRel (BotCut c) Eq u.2.1 σ →
      ∃ σ' : Cfg 𝔸 S W Fml Y, (sys M sem E).Reach (u.1, σ, u.2.2) (u'.1, σ', u'.2.2) ∧
        PRel (BotCut c) Eq u'.2.1 σ' :=
  proof_botCut_reach hr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- A finite run of the pool of the one thread that is the loop cut off after `n` rounds, and then
`⊥`, is a run of the pool of the one thread `c† a`: to the same state of the environment; and to the same
pool, if that has no thread. -/
theorem botCut_reach_one {E : Env 𝔸 W Fml Y} (n : ℕ) {D D' : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸}
    {a : A} {p : Part 𝔸 W Fml} {o : Option Fml} {q q' : E.Q} {σ' : Cfg 𝔸 S W Fml Y}
    (hr : (sys M sem E).Reach (D, Cfg.one T t (Tree.cutOff c (fun _ => ⊥) n a) p o, q)
      (D', σ', q')) :
    ∃ τ' : Cfg 𝔸 S W Fml Y,
      (sys M sem E).Reach (D, Cfg.one T t (Tree.dagger c a) p o, q) (D', τ', q') ∧
        (σ'.pool.dom = ∅ → τ' = σ') :=
  proof_botCut_reach_one n hr

end CutBot

section Rounds'

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- **`n` rounds of `c'` from the image of a state, and then `⊥`, are below `n` rounds of `c` from the state,
and then `⊥`.** -/
theorem Le.unif_cutBot (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.cutOff c' (fun _ => ⊥) n (τ a)) (Tree.cutOff c (fun _ => ⊥) n a) p :=
  Le.proof_unif_cutBot H hle n hsd ha hm

/-- **Uniformity, the finite runs, the other way.**  Let a round of `c'` from the image of the state be
below a round of `c` with `τ` after, at each part of `J`.  Then what the pool of `c'† (τ a)` shows by a
finite run, the pool of `c† a` shows, at each part of `J`: the clauses `ends` and `covers` of
`c'† (τ a) ≤ c† a`. -/
theorem showsFin_unif' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  proof_showsFin_unif' H hle hsd ha hm

/-- **Uniformity, the finite runs, for `≃`.**  If a round of `c` with `τ` after and a round of `c'` from the
image of the state are `≃` at each part of `J`, the pools of `c† a` and of `c'† (τ a)` show the same by finite
runs. -/
theorem showsFin_unif_equiv (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Equiv M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p ∧
      ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  proof_showsFin_unif_equiv H hle hsd ha hm

end Rounds'

end Pool

end SSA
