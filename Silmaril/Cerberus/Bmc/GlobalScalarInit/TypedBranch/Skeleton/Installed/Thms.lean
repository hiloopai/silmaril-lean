module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed

/-- Closed check of the reified occurrences and printed definitions. -/
theorem certified : Certificate recorded := Proofs.recorded_certificate

/-- Transport to the original lookups of a successful ordered packet check. -/
theorem connected {ins gen defs} {t : Tape} (h : connect ins gen defs = some t) :
    Certificate t ∧ Ordered ins gen defs ∧
    t.installed = (ins[·]?) ∧ t.generic = (gen[·]?) ∧ t.display = (defs[·]?) :=
  Proofs.connected h

theorem inactive :
    displayed.ptr = .null ∧ displayed.active.apply .e4 = false ∧
    displayed.observe .e4 = ⟨4,.store,1,none⟩ ∧
    displayed.base.apply .e4 = ⟨67484⟩ ∧ displayed.last.apply .e4 = ⟨67487⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem base_iff {t : Tape} (h : Certificate t) (c : Completion) :
    Holds t c 490 ↔ c.nullIndex = 67484 := Proofs.base_iff h c

theorem max_iff {t : Tape} (h : Certificate t) (c : Completion) :
    Holds t c 497 ↔ c.nullIndex = 67484 := Proofs.max_iff h c

/-- One shared total selector extension satisfies both actual roots.
A second extension of precisely the same display falsifies each. -/
theorem completions :
    (Holds recorded satisfying 490 ∧ Holds recorded satisfying 497) ∧
    (¬ Holds recorded alternative 490 ∧ ¬ Holds recorded alternative 497) :=
  ⟨⟨(base_iff certified _).mpr rfl,(max_iff certified _).mpr rfl⟩,
   ⟨mt (base_iff certified _).mp (by decide),mt (max_iff certified _).mp (by decide)⟩⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed
