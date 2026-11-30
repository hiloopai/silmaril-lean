module

public import Silmaril.Semantics.CallComponent.Compact.Defs
import Silmaril.Proofs.Semantics.CallComponent.Compact

public section

namespace Silmaril.Semantics.CallComponent.CompactCut

variable {Kind : Type} {c : CompactCut} {g : Graph String String Kind}

theorem check_iff : c.check g = true ↔ c.Valid g := Proofs.check_iff

/-- A named wildcard gives every member an admitted call at the recorded outside site. -/
theorem wildcard_covers (valid : c.Valid g) {port : OpenIngress} (named : port ∈ c.openIngress)
    {target : String} (member : target ∈ c.component.members) :
    ∃ row ∈ g.sites, row.origin.key = port.fromSite ∧
      row.origin.caller ∉ c.component.members ∧ target ∈ c.component.members ∧
      row.Admits target :=
  Proofs.wildcard_covers valid named member

/-- An admitted outside call is covered by its listed port or by a site wildcard. -/
theorem incoming (valid : c.Valid g) {e : Event String String Kind} (event : g.Admits e)
    (outside : e.origin.caller ∉ c.component.members) (inside : e.target ∈ c.component.members) :
    c.component.HasEntry (some e.origin.key) e.target ∨
      ∃ port ∈ c.openIngress, port.fromSite = e.origin.key :=
  Proofs.incoming valid event outside inside

end Silmaril.Semantics.CallComponent.CompactCut
