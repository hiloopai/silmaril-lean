module

public import Silmaril.SSA.RecordBasis.Witness.Defs
import Silmaril.Proofs.SSA.RecordBasis.Hiding

/-! # Exact tests for Neel Krishnaswami’s existential rule

New equivalences for the original standard refined SSA. Use the
joint basis *after* hiding, with one witness orbit at each admitted
heap. See the [guide](../README.md).
-/

public section

namespace SSA.RecordBasis

open Ref Nom SSA.Std RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
    {A Y : sig.Ty} {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}
    {P : Assn (model N) (A :: Y :: Γ)}

/-- Choose one stabilizer orbit of witnesses at each minimal owned
heap. This is a restriction of the given predicate, with the same
witness sort and no new term. -/
theorem witness_basis (P : Assn (model N) (A :: Y :: Γ)) :
    ∃ R, R.Entails P ∧ hidden R = basis (hidden P) ∧ OneOrbit R :=
  Proofs.witness_basis P

/-- For the same terms and exits, preserve the premise and reflect
derivability of the desired conclusion. -/
theorem hiding_basis (d : EqAt L.wk t.wk u.wk P) :
    ∃ R, R.Entails P ∧ hidden R = basis (hidden P) ∧ OneOrbit R ∧ EqAt L.wk t.wk u.wk R ∧
      (EqAt L t u (hidden P) ↔ EqAt L t u (hidden R)) :=
  Proofs.hiding_basis d

/-- Exact at the given context and witness type, over all record shapes. -/
theorem ex_failure_iff : ExFailure N Γ Y ↔ OrbitFailure N Γ Y :=
  Proofs.ex_failure_iff

/-- After settling meet in this context, test only inputs whose
argument is ambiguous and introduces names even in the witness context. -/
theorem ambiguous_iff (meet : ¬ ReducedFailure N Γ) : ExFailure N Γ Y ↔ AmbiguousFailure N Γ Y :=
  Proofs.ambiguous_iff meet

/-- Exact disjunction with no premise about either open problem.
The second test has one of the four standard base witness sorts. -/
theorem all_failure_iff :
    (∃ Γ Y, ExFailure N Γ Y) ↔
      (∃ Γ, ReducedFailure N Γ) ∨ (∃ Γ b, AmbiguousFailure N Γ (.base b)) :=
  Proofs.all_failure_iff

end SSA.RecordBasis
