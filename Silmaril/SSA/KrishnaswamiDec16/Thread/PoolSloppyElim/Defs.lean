module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyElim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The exchanges are taken out

An infinite run of the pool with exchanges, from a state whose names are known and whose pool is
good, is an infinite run of the pool beside `E`, with its steps as moves, marked at the states of
`E` in `F` (`gsys_inf_real`).

* `gbudUp_sim`: at a state of `F` the budget does not matter.
* `gsys_inf_bounded`: an infinite run has a bounded budget, up to its first marked move: the
  budget is the number of the steps that cost on the way.
* `gmove_real`: one move of the pool with exchanges, from a state with a bounded budget, is a
  move of the pool.  A step after an exchange is a step of the thread, by `unexchange`: the run
  after it is another run, with the same budget.  At a state of `F` the step of the thread is
  marked; at another state the step has taken one from the budget.
* `real_of_bounded`: the pool comes to a marked move, by induction on the budget and on the
  moves of the run up to its marked move.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-! ## At a state of `F` the budget does not matter -/

variable (E F) in
/-- Two states of the pool with exchanges at a state of `F`, the same but for the budget. -/
def GBudUp (u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q) : Prop :=
  F u.2.2.2.2 ∧ u'.1 = u.1 ∧ u'.2.1 = u.2.1 ∧ u'.2.2.2 = u.2.2.2

/-! ## A bounded budget -/

/-- A budget that is unbounded, or at least `k`. -/
def BGe (k : ℕ) (b : Option ℕ) : Prop := ∀ j, b = some j → k ≤ j

/-! ## One move -/

variable (M sem E F) in
/-- The pool beside `E` with its steps as moves, marked at the states of `E` in `F`. -/
abbrev markSys : Sys (Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) :=
  (sys M sem E).mark fun u => F u.2.2

variable (M sem E F) in
/-- The invariant of the pool, at a budget: the state with more names known, the budget and names
for the threads is a state of the pool with exchanges with an infinite run, whose names are known
and whose pool is good. -/
def EInv (b : Option ℕ) (x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  ∃ (D : Finset 𝔸) (K : KMap 𝔸), x.1 ⊆ D ∧ E.Marks F D ∧
    GInv M sem E (D, x.2.1, (b, K, x.2.2)) ∧ (gsys M sem E F).Inf (D, x.2.1, (b, K, x.2.2))

variable (M sem E F) in
/-- The pool comes to a marked move, to a state of the invariant. -/
def Comes (x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  ∃ x₁ x₂, (markSys M sem E F).Reach x x₁ ∧ (markSys M sem E F).move x₁ true x₂ ∧
    ∃ b, EInv M sem E F b x₂

end Pool

end SSA
