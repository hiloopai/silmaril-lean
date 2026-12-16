module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Traces
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.External
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Recording
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Nested.Projection

/-! # Recovering native outcomes from complete trace observations -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested

open Silmaril.Isotope LambdaSSA.Resumption Flat.Faults
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile}
  {I : Φ → Value α → σ → Value α → σ → Prop}
  {F : Φ → Value α → σ → σ → Prop} {D : Φ → Value α → σ → Prop}
  {env : Env α} {c d : LambdaSSA.Region Φ} {r : Region p Φ} {s t : σ}

theorem external_cases :
    LambdaSSA.Semantics.External.Diverges I D (.region env c s) ↔
      LambdaSSA.Semantics.Diverges I (.region env c s) ∨ ∃ f x m, Requests I env c s f x m ∧ D f x m :=
  Proofs.SSA.IndexedLambdaSSA.Nested.external_cases

/-- Divergence inside a primitive needs a witness in the model. A
request with no outcomes cannot supply that witness. -/
theorem divergence_cases :
    ((runs I F D).region env r).diverges s ↔
      Forever I (startRegion env r.expand) s ∨ ∃ f x m, Offers I env r s f x m ∧ D f x m := by
  simp only [diverges_iff, external_cases, offers_iff, native_forever_iff]

namespace Trace

/-- No finite machine execution is lost by counting completed responses. -/
theorem record_run {a b : Control α Φ} (run : Run I a s b t) :
    ∃ (xs : List (Exchange Φ α)) (m : Nat → σ), m 0 = s ∧ m xs.length = t ∧
      Admits I (finite xs) m ∧ Run (replay (finite xs)) a 0 b xs.length :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.record_run run

theorem return_iff {j : Nat} {v : Value α} :
    LambdaSSA.Semantics.Region.Eval I env c s j v t ↔
      ∃ xs m, m 0 = s ∧ m xs.length = t ∧ binary I F D env c (.finite m xs (.ret j v)) :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.return_iff

theorem offer_iff {f : Φ} {v : Value α} :
    Requests I env c s f v t ↔
      ∃ xs m, m 0 = s ∧ m xs.length = t ∧ binary I F D env c (.finite m xs (.call f v .pending)) :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.offer_iff

/-- Existence of an infinite internal run is exhausted by these two
kinds of histories. Both can occur in a nondeterministic model. -/
theorem internal_record_iff :
    LambdaSSA.Semantics.Diverges I (.region env c s) ↔
      (∃ xs m, m 0 = s ∧ binary I F D env c (.finite m xs .silent)) ∨
      (∃ xs m, m 0 = s ∧ binary I F D env c (.infinite m xs)) :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.internal_record_iff

theorem native_of_traces (h : binary I F D env c = binary I F D env d) :
    native I F D env c = native I F D env d :=
  Proofs.SSA.IndexedLambdaSSA.Nested.Trace.native_of_traces h

/-- A successful comparison with an independently supplied candidate
implies agreement of all three may-outcomes in this very model. -/
theorem outcomes_of_traces (h : written I F D env r = binary I F D env c) :
    (runs I F D).region env r = native I F D env c :=
  (region_eq I F D env r).trans (native_of_traces ((candidate_iff I F D env r c).mp h))

end Trace
end Silmaril.SSA.IndexedLambdaSSA.Nested
