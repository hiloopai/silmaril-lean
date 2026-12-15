module

public import Silmaril.SSA.Krishnaswami.Thread.World.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Total.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The total mode: no deadlock, and no infinite run (lab-assertions-threads.md §9)

In the total mode every thread is safe at a stage of the least relation, and the clauses ask that
the levels are respected.

* `GoodAt.waits`: a thread of a good state that has not ended and is not enabled waits for a thread
  that has not ended, or for a lock that a thread that has not ended holds; the level of that thread
  or lock is below its own level and below every level of its lockset.
* `GoodAt.enabled_nonempty`: so a good state that is not done has an enabled thread.  No deadlock.
* `GoodAt.turn_total`, `GoodPool.body_total`: one turn of the loop does not diverge and is not
  blocked.
* `GoodPool.run_total`: `run` of a good state does not diverge and is not blocked, if the family is
  well founded.  The measure of the state goes down at every turn.
* `run_tripleTotal`: if the main thread `c` is in the least relation with each `(h, ∅)` for `h ∈ P`,
  then `run (init c) : P ⟶↓ 𝒬⁺`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {tot : Prop} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {ρ : Type*} {Sf : ρ → SafeRel 𝔸 S W Fml X} {lt : ρ → ρ → Prop}
  {𝒬 : Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {σ : St 𝔸 S X}
  {k : W} {Qa Rl : 𝔸 → Fml} {P : Thr 𝔸 → Part 𝔸 W Fml} {Rp : 𝔸 → Part 𝔸 W Fml}
  {xT xL : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml} {Rk : Thr 𝔸 → ρ} {Ob : Thr 𝔸 → Finset ℕ} {μ : Multiset ρ}

/-- Something of the level `n` is waited for: a child that has not ended, or a lock that a thread
that has not ended holds. -/
def Awaited (lvl : Fml → ℕ) (σ : St 𝔸 S X) (Qa : 𝔸 → Fml) (Ob : Thr 𝔸 → Finset ℕ) (n : ℕ) : Prop :=
  (∃ a ta, σ.tree (Sum.inl a) = some ta ∧ ¬ Ended ta ∧ lvl (Qa a) = n) ∨
    ∃ j tj, σ.tree j = some tj ∧ ¬ Ended tj ∧ n ∈ Ob j

end Machine

end SSA
