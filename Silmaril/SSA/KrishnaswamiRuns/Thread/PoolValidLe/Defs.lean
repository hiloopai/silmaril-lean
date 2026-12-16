module

public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidLe.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

/-!
# The order carries validity on runs down (invariant-safety.md 2 (a), (H3); decision 64)

If `c ≤ c'` at a part and `c'` is valid on runs with it, for a postcondition, then `c` is valid on runs
with it, for the same postcondition.  So two trees that are equal in the order have the same
triples, read on runs.

The order is the order of today (`LeS`): its two sides are safe (`SafeD`) for any result.  So the
lower side has no fault on its runs, and stops as it may, by (H2).  What the order carries is the
postcondition of the results: a result of `c` is taken by the environment in one more move, the
upper side comes to the same state of that environment (`covers`), and so has the same result in
its outbox, where it is in the postcondition.  When the order asks of its sides no fault on the
runs in place of safety ((O2)), the first half is the hypothesis and the second is as here.

The two runs know different names.  So the postcondition is asked not to tell apart two sets of
names known that both have the names known at the start and the names of the result.

* `TakeQ`, `Env.take`: the environment `E`, which may take one result by `cont`, and then has no move.
  `Env.Named.take`: it has names if `E` has.
* `take_lift`: a run beside `E` is a run beside `E.take`.  `take_reach_inv`: a run beside `E.take` is a run
  beside `E`, or one followed by the move that takes a result of the outbox.
* `LeS.validRuns`: **the order carries (R) down.**  `EquivS.validRuns_iff`: equal trees have the same
  triples.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-! ## The environment that takes one result -/

/-- The states of `E.take`: a state of `E`, or the part and the label after the move that takes a
result. -/
inductive TakeQ (Q : Type u) (𝔸 W Fml X : Type u) [DecidableEq 𝔸] : Type u
  /-- a state of `E` -/
  | run (q : Q)
  /-- after the move: the part of the environment, and the label of the move -/
  | took (g : Part 𝔸 W Fml) (l : MvLbl 𝔸 W Fml X)

/-- The environment `E`, which may take one result of the outbox, with the run token of its thread,
and then has no move.  The state after has the part of `E` with the part of the result and the
token, and the label of the move. -/
def Env.take (E : Env 𝔸 W Fml X) : Env 𝔸 W Fml X where
  Q := TakeQ E.Q 𝔸 W Fml X
  part x := match x with
    | .run q => E.part q
    | .took g _ => g
  move x B N l acc x' :=
    (∃ q q', x = .run q ∧ x' = .run q' ∧ E.move q B N l acc q') ∨
    (∃ q g' t y r o p', x = .run q ∧ x' = .took g' l ∧ l = .cont t y r o ∧ B = ∅ ∧ N = ∅ ∧
      acc = false ∧ Join r (optTok W t o) p' ∧ Join (E.part q) p' g')

variable [Nominal 𝔸 X]

/-- The permutations act on the states of `E.take`. -/
def TakeQ.smul {Q : Type u} [MulAction (FinPerm 𝔸) Q] (π : FinPerm 𝔸) :
    TakeQ Q 𝔸 W Fml X → TakeQ Q 𝔸 W Fml X
  | .run q => .run (π • q)
  | .took g l => .took (π • g) (π • l)

instance Env.takeMulAction (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.take.Q where
  smul π x := TakeQ.smul π x
  one_smul x := by
    cases x with
    | run q => exact congrArg TakeQ.run (one_smul _ q)
    | took g l =>
      show TakeQ.took ((1 : FinPerm 𝔸) • g) ((1 : FinPerm 𝔸) • l) = _
      rw [one_smul, one_smul]
  mul_smul π ρ x := by
    cases x with
    | run q => exact congrArg TakeQ.run (mul_smul π ρ q)
    | took g l =>
      show TakeQ.took ((π * ρ) • g) ((π * ρ) • l) = TakeQ.took (π • ρ • g) (π • ρ • l)
      rw [mul_smul, mul_smul]

end Pool

end SSA
