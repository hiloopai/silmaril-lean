module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolUnif

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnif.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Uniformity for the order of pools: the rounds, and the finite runs

A loop `c` at the states `A` and a loop `c'` at the states `A'`, with a function `τ : A → A'` that runs
no code.  `J` is an invariant of `c` and `J'` of `c'`, and `τ` takes `J` to `J'` (`UnifHyp`).  The premise of
uniformity is that a round of `c`, with `τ` after the state that goes round, and a round of `c'` from
the image of the state are in the order of pools, at each part of `J`; one way or the other.

* `Tree.rmap τ`: the results of a round, with `τ` at a state that goes round.
* `Le.rounds_unif`, `Le.rounds_unif'`: `n` rounds of `c`, with `τ` after, and `n` rounds of `c'` from the image
  of the state are in the order, one way or the other.
* `Le.unif_cutOff`: `n` rounds of `c`, and then the loop of `c'` from the image of the state, are below the
  loop of `c'`.  `showsFin_unif`: **what the pool of `c† a` shows by a finite run, the pool of `c'† (τ a)`
  shows.**
* `Le.unif_cutBot`: `n` rounds of `c'` from `τ a`, and then `⊥`, are below `n` rounds of `c` from `a`, and then
  `⊥`.  `cutBot_reach`: a finite run of a pool whose loops are cut off at `⊥` is a run of the pool of
  the loops.  `showsFin_unif'`: **what the pool of `c'† (τ a)` shows by a finite run, the pool of `c† a`
  shows.**
* `showsFin_unif_equiv`: both, from a premise that is `≃`.

Nothing is asked here that relates the names of a state and of its image: the finite runs go by
induction on the rounds, and the next round of `c` starts at the end of the round of `c` itself.
-/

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

section Rounds

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHypRev.mono (H : UnifHypRev M sem J J' sd c c' τ) {sd' : Finset 𝔸} (h : sd ⊆ sd') :
    UnifHypRev M sem J J' sd' c c' τ :=
  UnifHypRev.proof_mono H h

/-! ## The finite runs, one way -/

/-- **`n` rounds of `c`, and then the loop of `c'` from the image of the state, are below the loop of `c'`
from the image of the first state.** -/
theorem LeRev.unif_cutOff (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.cutOff c (fun x => Tree.dagger c' (τ x)) n a) (Tree.dagger c' (τ a)) p :=
  LeRev.proof_unif_cutOff H hle n hsd ha hm

end Rounds

/-! ## The finite runs, the other way -/

section Rounds'

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- **`n` rounds of `c'` from the image of a state, and then `⊥`, are below `n` rounds of `c` from the state,
and then `⊥`.** -/
theorem LeRev.unif_cutBot (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    (n : ℕ) {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.cutOff c' (fun _ => ⊥) n (τ a)) (Tree.cutOff c (fun _ => ⊥) n a) p :=
  LeRev.proof_unif_cutBot H hle n hsd ha hm

end Rounds'

end Pool

end SSA
