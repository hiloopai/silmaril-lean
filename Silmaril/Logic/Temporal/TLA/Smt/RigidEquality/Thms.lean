module

public import Silmaril.Logic.Temporal.TLA.Smt.RigidEquality.Defs
public import Silmaril.Logic.Consequence.Resolution.RigidEquality.Thms
public import Silmaril.Logic.Reduction.Defs
public import Mathlib.Data.List.Forall2
import Silmaril.Proofs.Logic.Temporal.TLA.Smt.RigidEquality

public section

namespace Silmaril.Logic.Temporal.TLA.Smt.RigidEquality

open ProofFrontEnd (Interpretation Obligation)
open DataElab (Valuation)
open Resolution (BindingId)
open Silmaril.Consequence (Line)
open Silmaril.Consequence.Refutation (Unsat)
open Silmaril.Consequence.Resolution (Clause neg)
open Silmaril.Consequence.Resolution.RigidEquality (Holds Rule)

/-- Looking up the generated name recovers the source identity at that index. -/
theorem symbolIdentity_of_idx {ids : List BindingId} {id : BindingId} {i : Nat}
    (h : ids.idxOf? id = some i) : symbolIdentity ids (symbolName i) = some id :=
  Silmaril.Proofs.Logic.Temporal.TLA.Smt.RigidEquality.symbolIdentity_of_idx h

/-- Every emitted premise preserves truth in order, and the last assertion denies the goal. -/
theorem preserves_assertions {V : Type} {obligation : Obligation} {problem : Problem}
    (encoded : encode obligation = .ok problem) (model : Interpretation V) (v : Valuation V) :
    let smt := assignment problem.ids model v
    List.Forall₂ (fun p φ => p.holds model v ↔ Holds smt φ) (Smt.premises obligation) problem.premises ∧
      (¬ obligation.goal.holds model v ↔ Holds smt (neg problem.goal)) :=
  Silmaril.Proofs.Logic.Temporal.TLA.Smt.RigidEquality.preserves_assertions encoded model v

theorem valid_of_refutes {V : Type} {obligation : Obligation} {problem : Problem}
    (encoded : encode obligation = .ok problem)
    (refutes : Unsat (Holds (decls := problem.declarations)) problem.assertions)
    (model : Interpretation V) : obligation.Valid model :=
  Silmaril.Proofs.Logic.Temporal.TLA.Smt.RigidEquality.valid_of_refutes encoded refutes model

/-- Each admitted source obligation emits one fixed-signature refutation problem. -/
@[expose] def reduction {V : Type} (model : Interpretation V) :
    SoundReduction (fun input : Admitted => input.obligation.Valid model)
      (fun p : Problem => Unsat (Holds (decls := p.declarations)) p.assertions) :=
  SoundReduction.ofFunction Admitted.problem fun input proved =>
    valid_of_refutes input.encoded proved model

/-- Select the existing checker for the emitted declaration signature and assertion list. -/
@[expose] def checker :
    SoundChecker (fun p : Problem => Unsat (Holds (decls := p.declarations)) p.assertions)
      (fun _ => List (Line Rule Clause)) :=
  ⟨fun p => (Consequence.Resolution.RigidEquality.checker p.declarations).check p.assertions,
    fun h => (Consequence.Resolution.RigidEquality.checker _).sound h⟩

end Silmaril.Logic.Temporal.TLA.Smt.RigidEquality
