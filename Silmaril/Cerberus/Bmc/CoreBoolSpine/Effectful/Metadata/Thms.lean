module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Metadata.Defs
public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Thms
import Silmaril.Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.Metadata.Correctness

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata

open Core Preexec PreexecCat CoreActionMetadata Silmaril.Logic.Smt

/-- Every row is checked against the exact source occurrence, including in an
inactive arm, and is used to lower that same expression. The result's
alignment certificate indexes the rows in generated Preexec order. -/
theorem generate_exact {M : MemoryModel} {a : Type} (allowed : List Sym) (n : Nat)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (r : Result M a)
    (h : generate allowed n e deps = some r) :
    Effectful.lower allowed n (fun path _ => Entries.leafAt r.generated.rows path) e deps =
        some ⟨r.plan, r.generated.preexec⟩ ∧
      List.Forall₂ (RowMatches (armIds r.plan.shape.path)) (occurrences [] e) r.generated.rows :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata.generate_exact allowed n e deps r h

/-- At each Preexec vertex, the same position identifies the source occurrence,
its certified row, the generated action signature, and the form used by SMT. -/
theorem vertex_exact {M : MemoryModel} {a : Type} {allowed : List Sym} {n : Nat}
    {e : Expr M a BaseType Sym} {deps : DependencyCandidates} {r : Result M a}
    (h : generate allowed n e deps = some r) (v : Vertex r.generated.preexec)
    (sameLoc : Cat.Matrix (ids r.generated.preexec).length)
    (value : BaseWitness.ValueFacts (ids r.generated.preexec).length) :
    ∃ path act,
      (occurrences [] e)[v.val]? = some (path, act) ∧
      r.generated.rows[v.val]? = some (path, r.generated.entry v) ∧
      Classifies (r.generated.entry v).id act (r.generated.entry v) ∧
      some (r.generated.entry v).signature =
        ((allActions r.generated.preexec).map (fun x => (x.id, x.polarity)))[v.val]? ∧
      ((r.metadata sameLoc value).event v).form = (r.generated.entry v).form :=
  Proofs.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata.vertex_exact h v sameLoc value

variable {M : MemoryModel} {a : Type}

/-- SAT uses generated event forms and the one-thread profile, and checks
witnesses against the supplied location and value facts. -/
theorem sat_iff (r : Result M a) (sameLoc : Cat.Matrix (ids r.generated.preexec).length)
    (value : BaseWitness.ValueFacts (ids r.generated.preexec).length) : (r.script sameLoc value).Sat ↔
    ∃ (v : Fin r.plan.keys.length → Bool) (w : WitnessSmt.Choices (ids r.generated.preexec).length),
      WitnessSmt.Passes ((r.metadata sameLoc value).fixed v) w :=
  Effectful.sat_iff (plan := r.plan) (r.metadata sameLoc value)

/-- A satisfying model supplies its own selectors and clocks at a valuation
that passes using the generated event forms. -/
theorem decode_of_holds (r : Result M a) (sameLoc : Cat.Matrix (ids r.generated.preexec).length)
    (value : BaseWitness.ValueFacts (ids r.generated.preexec).length) {ρ : Model}
    (h : (r.script sameLoc value).Holds ρ) :
    ∃ (v : Fin r.plan.keys.length → Bool) (hr : @WitnessSmt.InRange (ids r.generated.preexec).length ρ),
      WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
      WitnessSmt.Passes ((r.metadata sameLoc value).fixed v) (WitnessSmt.decode ρ hr) :=
  Effectful.decode_of_holds (plan := r.plan) (r.metadata sameLoc value) h

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.CheckedMetadata
