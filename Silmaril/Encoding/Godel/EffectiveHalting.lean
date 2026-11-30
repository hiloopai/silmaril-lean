module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# Effective reductions from halting

The source problem asks whether a Mathlib `Nat.Partrec.Code` halts on a fixed input `n`.
For a target predicate `p` on a `Primcodable` query type, supply a `ManyOneReducible`
witness `⟨compile, hcompile, hsim⟩`. Here `compile` is a total translation,
`hcompile` proves `Computable compile`, and `hsim` proves
`(c.eval n).Dom ↔ p (compile c)` for every source code `c`.

For a target evaluator, take `p` to be its domain predicate. The equivalence only
compares termination at translated queries for one fixed source input. An encoding
roundtrip establishes an identity about data. The reduction requires both a
computability proof and a termination equivalence.

The conclusions use `ComputablePred` and `REPred` with the chosen `Primcodable`
instance. For a partial recursive target evaluator, `Partrec.dom_re` also gives
semidecidability of its domain.
-/

public section

namespace Silmaril.Encoding.Godel

open Nat.Partrec (Code)

variable {α : Type*} [Primcodable α] {p : α → Prop} {n : Nat}

/-- A computable many-one reduction from fixed-input halting rules out a computable decider. -/
theorem not_computable_of_halting_reduction
    (reduction : ManyOneReducible (fun c : Code => (c.eval n).Dom) p) : ¬ ComputablePred p :=
  fun hp => ComputablePred.halting_problem n
    (ComputablePred.computable_of_manyOneReducible reduction hp)

/-- A computable many-one reduction from fixed-input halting rules out a semidecider for the
complement. -/
theorem not_re_complement_of_halting_reduction :
    ManyOneReducible (fun c : Code => (c.eval n).Dom) p → ¬ REPred (fun a => ¬ p a)
  | ⟨compile, hcompile, hsim⟩, hp => ComputablePred.halting_problem_not_re n <|
      (show REPred (fun c => ¬ p (compile c)) from Partrec.comp hp hcompile).of_eq
        (fun c => (hsim c).not.symm)

end Silmaril.Encoding.Godel
