module

public import Silmaril.Dwarf.Bindings.Graph.Defs
public import Silmaril.Dwarf.Bindings.Projection.Thms
import Silmaril.Proofs.Dwarf.Bindings.Graph

public section
namespace Silmaril.Dwarf.Bindings.Graph

variable {cat : Info.Catalog} {p : Info.Profile} {pin : Info.Target} {ds : List Info.Die}

theorem subtree_exact (ok : subtree cat p pin = .ok ds) : Exact cat p pin ds :=
  Proofs.Dwarf.Bindings.Graph.subtree_exact ok

theorem ids_exact (ok : Exact cat p pin ds) (r : Role) (id : DieId) :
    id ∈ ids pin ds r ↔ Candidate pin r id :=
  Proofs.Dwarf.Bindings.Graph.ids_exact ok r id

theorem ids_ordered (ok : Exact cat p pin ds) (r : Role) :
    (ids pin ds r).Pairwise (fun a b => a.offset < b.offset) :=
  Proofs.Dwarf.Bindings.Graph.ids_ordered ok r

end Silmaril.Dwarf.Bindings.Graph
end
