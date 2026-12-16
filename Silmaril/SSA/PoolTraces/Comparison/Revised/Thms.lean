module

public import Silmaril.SSA.PoolTraces.Comparison.Revised.Defs
import Silmaril.Proofs.SSA.PoolTraces.Comparison.Revised

/-! Pool uniformity with the revised precision rule for release.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnif.lean` at
`80af2fe13a635dcfe2aaed09ec869b06abf3b19f`,
`lean/SSA/Thread/PoolUnif2.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/projects/ssa-pool-comparison.md`. -/

public section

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

/-- The observed runs do not depend on which safety check was used. -/
theorem LeRev.toPinned {X : Type u} [Nominal 𝔸 X] {D : Finset 𝔸}
    {u v : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : LeRev M sem D u v p) : Le M sem D u v p :=
  LeRev.proof_toPinned h

/-- Forget the additional precision obligation on release. -/
theorem UnifHypRev.toPinned (H : UnifHypRev M sem J J' sd c c' τ) :
    UnifHyp M sem J J' sd c c' τ :=
  UnifHypRev.proof_toPinned H

/-- A tree that is safe for `J` at the states after it, with `τ` at those states, is safe for `J'` after
them. -/
theorem UnifHypRev.safe_rmap (H : UnifHypRev M sem J J' sd c c' τ) {D : Finset 𝔸}
    {t : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ht : M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D t p) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.bind t (Tree.rmap τ)) p :=
  UnifHypRev.proof_safe_rmap H hsd ht

/-- `n` rounds of `c`, with `τ` at the states after them, are safe, for `J'` after them. -/
theorem UnifHypRev.safe_rounds_rmap (H : UnifHypRev M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  UnifHypRev.proof_safe_rounds_rmap H n hsd ha hm

/-- `n` rounds of `c'` from the image of a state of `J` are safe, for `J'` after them. -/
theorem UnifHypRev.safe_rounds' (H : UnifHypRev M sem J J' sd c c' τ) (n : ℕ) {D : Finset 𝔸}
    {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (Tree.rounds c' n (τ a)) p :=
  UnifHypRev.proof_safe_rounds' H n hsd ha hm

/-- **The rounds, one way.**  If a round of `c` with `τ` after is below a round of `c'` from the image of
the state, at each part of `J`, then so are `n` rounds. -/
theorem LeRev.rounds_unif (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) (Tree.rounds c' n (τ a)) p :=
  LeRev.proof_rounds_unif H hle n hsd ha hm

/-- **The rounds, the other way.**  If a round of `c'` from the image of the state is below a round of `c`
with `τ` after, at each part of `J`, then so are `n` rounds. -/
theorem LeRev.rounds_unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.rounds c' n (τ a)) (Tree.bind (Tree.rounds c n a) (Tree.rmap τ)) p :=
  LeRev.proof_rounds_unif' H hle n hsd ha hm

/-- **Uniformity, the finite runs, one way.**  Let a round of `c` with `τ` after be below a round of `c'`
from the image of the state, at each part of `J`.  Then what the pool of `c† a` shows by a finite run,
the pool of `c'† (τ a)` shows, at each part of `J`: the clauses `ends` and `covers` of `c† a ≤ c'† (τ a)`. -/
theorem showsFin_unifRev (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  proof_showsFin_unifRev H hle hsd ha hm

/-- **Uniformity, the finite runs, the other way.**  Let a round of `c'` from the image of the state be
below a round of `c` with `τ` after, at each part of `J`.  Then what the pool of `c'† (τ a)` shows by a
finite run, the pool of `c† a` shows, at each part of `J`: the clauses `ends` and `covers` of
`c'† (τ a) ≤ c† a`. -/
theorem showsFin_unifRev' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  proof_showsFin_unifRev' H hle hsd ha hm

/-- **Uniformity, the finite runs, for `≃`.**  If a round of `c` with `τ` after and a round of `c'` from the
image of the state are `≃` at each part of `J`, the pools of `c† a` and of `c'† (τ a)` show the same by finite
runs. -/
theorem showsFin_unif_equivRev (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      EquivRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' (τ a)) p ∧
      ShowsFinS M sem (fun _ => ∅) D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  proof_showsFin_unif_equivRev H hle hsd ha hm

/-- **Uniformity, `c'† (τ a) ≤ c† a`.**  Let the invariant `J` of `c` go into the invariant `J'` of `c'`
along `τ`, let both bodies be safe from their invariants, and let `c' (τ a) ≤ c a ; (id + τ)` at each
part of `J`.  Then `c'† (τ a) ≤ c† a` at each part of `J`. -/
theorem LeRev.unif' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p :=
  LeRev.proof_unif' H hle hsd ha hm

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- **Uniformity, `c† a ≤ c'† (τ a)`.**  Let the invariant of `c` be a set `J₀` with the names of the
loops, read with the names of the part known; let it go into the invariant `J'` of `c'` along `τ`, which
keeps the names of its states; let both bodies be safe from their invariants, and let
`c a ; (id + τ) ≤ c' (τ a)` at each part of the invariant.  Then `c† a ≤ c'† (τ a)` at each part of the
invariant. -/
theorem LeRev.unif (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    LeRev M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  LeRev.proof_unif H hJ₀ hN hle hsd ha hm

/-- **Uniformity, for `≃`.**  With the hypotheses of `Le.unif`, if `c a ; (id + τ) ≃ c' (τ a)` at each
part of the invariant, then `c† a ≃ c'† (τ a)` at each part of the invariant. -/
theorem EquivRev.unif (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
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
  EquivRev.proof_unif H hJ₀ hN hle hsd ha hm

end Pool

end SSA
