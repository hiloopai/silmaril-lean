module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.PoolTraces.Comparison.Revised.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolUnif2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnif2.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The rule of uniformity for the order of pools ((P4), loops; equations.md 4.6, `fix-unif`)

Two loops, with bodies `c : A → Tr (Y ⊕ A)` and `c' : A' → Tr (Y ⊕ A')`, and a map `τ : A → A'` of their
states.  The invariant `J` of the first goes into the invariant `J'` of the second along `τ`, and both
bodies are safe from their invariants (`UnifHyp`, `PoolUnif`).

* `Le.unif'`: if `c' (τ a) ≤ c a ; (id + τ)` at each part of `J`, then `c'† (τ a) ≤ c† a` at each part of
  `J`.  Nothing is asked of the names of `τ`.
* `Le.unif`: if `c a ; (id + τ) ≤ c' (τ a)` at each part of `J`, then `c† a ≤ c'† (τ a)` at each part of
  `J`, where `J` is a set `J₀` read with the names of the part known (`Machine.namesPost`), `J₀` has the
  names of the loops, and `τ` keeps the names of the states of `J₀` (`KeepsNames`): a state has no
  names but those of its image, of its part, and of the loops.
* `Equiv.unif`: the same for `≃`, with the hypotheses of `Le.unif`.

All three are cases of the theorem for two loops with states related by maps into a common type
(`infs_loop`, `divAt_loop`, `PoolLoopCong5`, `PoolLoopCong6`), with the finite clauses of `PoolUnif`.

**Why `τ` must keep the names, for `c† a ≤ c'† (τ a)`.**  The proof follows a run of the loop of `c'`,
and where a round of it ends in a state `b`, goes on with the loop of `c` at a state `a` with `τ a = b`,
which the order of the rounds gives.  The state `a` is chosen by an environment, which has to have
names: a permutation that fixes the names known must fix what it goes on with.  If `τ` forgets a name
of `a`, the environment can go on with any of the states over `b`, and they are not in one orbit of the
permutations that fix the names of the loops, unless the invariant says so.  The other way, the run
that is followed is that of the loop of `c`, and the state of the loop of `c'` to go on with is `τ a`: a
function.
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
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-- The hypotheses of uniformity are those for two loops with related states, the loop of `c'` first:
its states are related to those of the loop of `c` by `τ`. -/
theorem UnifHypRev.loopHyp' (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
    LoopHypD16 M sem J' J Set.univ sd c' c id τ :=
  UnifHypRev.proof_loopHyp' H hle

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

/-- The hypotheses of uniformity, with `τ` that keeps the names of the states of the invariant, are
those for two loops with related states, the loop of `c` first. -/
theorem UnifHypRev.loopHyp (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
    LoopHypD16 M sem (Machine.namesPost J₀) J' J₀ sd c c' τ id :=
  UnifHypRev.proof_loopHyp H hJ₀ hN hle

end Names

end Pool

end SSA
