module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows.Defs
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Rows.Projector

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows

theorem projectWith_wire {P I L V : Type} {index : P → I} {projector : Projector I L V} {depth : Nat}
    {physical : Semantics.Observation P} {logical : Observation V}
    (read : projectWith index projector depth physical = .ok logical) :
    ProjectionWireWith index projector physical logical :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Rows.projectWith_wire read

end Silmaril.Formats.Arrow.RecursiveSchema.Batch.Rows
