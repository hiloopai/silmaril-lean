module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Schema.Defs

/-! The BOOLEAN specialization of checked positional primitive paths. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Boolean

@[expose] public section

open Repeated

abbrev Path := PlainLeaf.Path
abbrev Plan := PlainLeaf.Plan
abbrev Plan.maxDefinition (plan : Plan) : Nat := PlainLeaf.Plan.maxDefinition plan
abbrev Plan.wrappers (plan : Plan) : List Nat := PlainLeaf.Plan.wrappers plan
abbrev Plan.maxRepetition (plan : Plan) : Nat := PlainLeaf.Plan.maxRepetition plan
abbrev Error := PlainLeaf.Error
abbrev At := PlainLeaf.At
abbrev physicalPaths := PlainLeaf.physicalPaths
abbrev makePlan := PlainLeaf.makePlan
abbrev PathWire := PlainLeaf.PathWire .boolean
abbrev Binding := PlainLeaf.Binding .boolean
abbrev Source := PlainLeaf.Source .boolean
abbrev bind := PlainLeaf.bind .boolean
abbrev openFile := PlainLeaf.openFile .boolean

end

end Silmaril.Formats.Parquet.RecursiveSchema.Boolean
