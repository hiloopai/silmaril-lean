module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Defs
public import Mathlib.Computability.Halting
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.EffectiveRuntime

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- A computable bounded halt test and a computable translation of fixed-input halting
to closed BLC programs would rule out a computable upper bound on `busyBeaver`.
The translation must preserve and reflect halting. -/
theorem not_computable_busyBeaver_bound {input : Nat} {compile : Nat.Partrec.Code → List Bool}
    (compileComputable : Computable compile)
    (compileExact : ∀ code, ∃ term, decode (compile code) = some term ∧ Closed term ∧
      ((code.eval input).Dom ↔ Halts term))
    (boundedComputable : Computable (fun query : List Bool × Nat =>
      (haltBitsWithin query.2 query.1).isSome))
    {bound : Nat → Nat} (upper : ∀ n, busyBeaver n ≤ bound n) : ¬ Computable bound :=
  Proofs.not_computable_busyBeaver_bound compileComputable compileExact boundedComputable upper

/-- The bounded runtime observer succeeds exactly on the bounded word halting predicate. -/
theorem haltBitsWithin_isSome_iff {bits : List Bool} {fuel : Nat} :
    (haltBitsWithin fuel bits).isSome = true ↔ HaltsWithin bits fuel :=
  Proofs.haltBitsWithin_isSome_iff

/-- The Boolean runtime observer is computable on words paired with contraction budgets. -/
theorem computable_haltBitsWithin_isSome :
    Computable (fun query : List Bool × Nat => (haltBitsWithin query.2 query.1).isSome) :=
  Proofs.computable_haltBitsWithin_isSome

/-- No total computable function bounds binary lambda busy beaver time at every bit length. -/
theorem no_computable_busyBeaver_upper_bound :
    ¬ ∃ bound : Nat → Nat, Computable bound ∧ ∀ n, busyBeaver n ≤ bound n :=
  Proofs.no_computable_busyBeaver_upper_bound

/-- Binary lambda busy beaver time is uncomputable. -/
theorem busyBeaver_not_computable : ¬ Computable busyBeaver :=
  fun computable => no_computable_busyBeaver_upper_bound ⟨busyBeaver, computable, fun _ => le_rfl⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda
