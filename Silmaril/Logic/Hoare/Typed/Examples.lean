module

import Silmaril.Logic.Hoare.Typed.Runs.Thms

/-! Public clients for typed and unindexed code. -/

namespace Silmaril.Logic.Hoare.Typed.Client

open Silmaril.Semantics.Operational

universe u v

private abbrev functions := Program.of (fun (X : Type u) (Y : Type v) => X → Y)

private def pureModel : Pointwise functions.{u, v} where
  State X := X
  Post _ Y := Set Y
  valid f q x := f x ∈ q
  ends _ _ := True

-- The proposition is about the actual function. The input and output
-- types, and the universes of their predicates, can differ.
example {X : Type u} {Y : Type v} (f : X → Y) (q : Set Y) :
    TotalCorrectness (logicFor functions pureModel) (f ⁻¹' q) f q :=
  ⟨fun _ h => h, fun _ _ => trivial⟩

example {P : Program} (M : Pointwise P) : WP (logicFor P M) := inferInstance

-- Neither witness lookup nor ordinary client code needs typed AST wrappers.
example {Prog A S E X : Type*} (M : HasRuns (Prog × A) S E X)
    (p : Set A) (c : Prog) (q : Set X) :
    Plain.TotalCorrectness (Plain.logicFor Prog M) p c q ↔ p ≤ Plain.wp (Plain.logicFor Prog M) c q :=
  total_iff_le_wp

example : ¬ Plain.TotalCorrectness (Plain.logicFor Unit Runs.choice) Set.univ () Set.univ :=
  Runs.may_partial_not_total.2.2

end Silmaril.Logic.Hoare.Typed.Client
