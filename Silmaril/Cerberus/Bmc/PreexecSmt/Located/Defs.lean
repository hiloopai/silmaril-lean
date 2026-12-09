module

public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
public import Silmaril.Cerberus.Bmc.SameLoc.Defs

/-! Location facts for `PreexecSmt.Metadata` from supplied evaluated address spans.
The spans, events and value facts are inputs; nothing here derives them from source. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.Located

open Preexec PreexecCat

variable {σ : Type} {p : Preexecution σ}

/-- Keep the supplied events and value facts, and take the location matrix from
`SameLoc.build` over the events' own kinds. Fails exactly when no matrix satisfies
the location equations. -/
def metadata (event : Vertex p → ConcreteRC11.Event) (span : Vertex p → SameLoc.Span)
    (value : BaseWitness.ValueFacts (ids p).length) : Option (Metadata p) :=
  (SameLoc.build (fun a => (event a).form.kind) span).map fun loc => ⟨event, loc, value⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.Located
