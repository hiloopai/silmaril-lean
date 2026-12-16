module

public import Silmaril.Dwarf.Bindings.Inheritance.Defs
import Silmaril.Proofs.Dwarf.Bindings.Inheritance

public section
namespace Silmaril.Dwarf.Bindings.Projection

variable {cat : Info.Catalog} {t s : Info.Target} {ps : List Info.Target}

theorem chain_sound (ok : chain cat t = .ok ps) :
    Follows cat t ps ∧ ((t :: ps).map identity).Nodup :=
  Proofs.Dwarf.Bindings.Inheritance.chain_sound ok

theorem origin_sound (ok : origin cat t = .ok s) :
    ∃ ps, Follows cat t ps ∧ ((t :: ps).map identity).Nodup ∧ terminal t ps = s :=
  Proofs.Dwarf.Bindings.Inheritance.origin_sound ok

/-- A present property overrides all later providers, even when its value is zero. -/
theorem provider_iff (attr : Property) :
    provider t ps attr = some s ↔ (s.die.attribute attr.code).isSome ∧
      ∃ before after, t :: ps = before ++ s :: after ∧
        ∀ p ∈ before, p.die.attribute attr.code = none := by
  simp [provider, List.find?_eq_some_iff_append]

theorem provider_none (attr : Property) :
    provider t ps attr = none ↔ ∀ p ∈ t :: ps, p.die.attribute attr.code = none := by
  simp [provider]

end Silmaril.Dwarf.Bindings.Projection
end
