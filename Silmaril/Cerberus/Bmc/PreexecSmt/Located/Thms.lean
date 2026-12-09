module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Located.Defs
public import Silmaril.Cerberus.Bmc.SameLoc.Thms
import Silmaril.Proofs.Cerberus.Bmc.PreexecSmt.Located

/-! Exact success of the span-checked metadata constructor, the location check
for every witness it feeds, and the composition with `PreexecSmt.script_sat_iff`. -/

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.Located

open Preexec PreexecCat

variable {σ : Type} {p : Preexecution σ}

/-- Success preserves the supplied events and value facts, and the location
matrix satisfies the `SameLoc` equations over those events' kinds and the spans. -/
theorem metadata_eq_some_iff (event : Vertex p → ConcreteRC11.Event) (span : Vertex p → SameLoc.Span)
    (value : BaseWitness.ValueFacts (ids p).length) (m : Metadata p) :
    metadata event span value = some m ↔ m.event = event ∧ m.value = value ∧
      ∀ a b, SameLoc.Equations (event a).form.kind (event b).form.kind (span a) (span b) (m.sameLoc a b) :=
  Proofs.metadata_eq_some_iff event span value m

/-- Failure means that no location matrix satisfies the equations for these spans. -/
theorem metadata_eq_none_iff (event : Vertex p → ConcreteRC11.Event) (span : Vertex p → SameLoc.Span)
    (value : BaseWitness.ValueFacts (ids p).length) :
    metadata event span value = none ↔ ∀ loc : Cat.Matrix (ids p).length,
      ¬ ∀ a b, SameLoc.Equations (event a).form.kind (event b).form.kind (span a) (span b) (loc a b) :=
  Proofs.metadata_eq_none_iff event span value

/-- Every concrete candidate built from the metadata passes the location check,
whatever its RF choices and clocks. -/
theorem checkWitness_candidate {event : Vertex p → ConcreteRC11.Event} {span : Vertex p → SameLoc.Span}
    {value : BaseWitness.ValueFacts (ids p).length} {m : Metadata p}
    (h : metadata event span value = some m) (w : WitnessSmt.Choices (ids p).length) :
    SameLoc.checkWitness (m.candidate w).witness span = true :=
  Proofs.checkWitness_candidate h w

/-- The same for the witness that the SMT encoding checks, at every valuation. -/
theorem checkWitness_fixed {event : Vertex p → ConcreteRC11.Event} {span : Vertex p → SameLoc.Span}
    {value : BaseWitness.ValueFacts (ids p).length} {m : Metadata p}
    (h : metadata event span value = some m) (v : σ) (w : WitnessSmt.Choices (ids p).length) :
    SameLoc.checkWitness ((m.fixed v).witness w) span = true :=
  Proofs.checkWitness_fixed h v w

/-- `PreexecSmt.script_sat_iff` for span-checked metadata: the expanded script is
satisfiable iff some choices give a consistent checked report whose witness
also satisfies the location equations. UB is not a rejection. -/
theorem script_sat_iff {event : Vertex p → ConcreteRC11.Event} {span : Vertex p → SameLoc.Span}
    {value : BaseWitness.ValueFacts (ids p).length} {m : Metadata p}
    (h : metadata event span value = some m) (hp : m.checkPartition = true) (v : σ) (display : Bool) :
    (m.script v).Sat ↔ ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧
      r.consistent = true ∧ SameLoc.checkWitness (m.candidate w).witness span = true :=
  Proofs.script_sat_iff h hp v display

end Silmaril.Cerberus.Bmc.PreexecSmt.Located
