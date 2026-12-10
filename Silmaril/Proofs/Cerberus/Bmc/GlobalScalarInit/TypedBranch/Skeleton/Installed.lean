module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Proofs

set_option maxRecDepth 8192 in
theorem recorded_certificate : Certificate recorded := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide +kernel,by decide +kernel,rfl⟩

theorem attached {t : Tape} (h : matchesCut t = true) : Certificate t := by
  obtain ⟨b,m,g,j,d⟩ := of_decide_eq_true h
  exact ⟨b,m,d,g.symm, j.symm, by rw [b, recorded_certificate.baseRoot],
    by rw [m, recorded_certificate.maxRoot],
    by rw [Tape.model, d]; exact recorded_certificate.interpretation⟩

theorem connected {ins gen defs} {t : Tape} (h : connect ins gen defs = some t) :
    Certificate t ∧ Ordered ins gen defs ∧
    t.installed = (ins[·]?) ∧ t.generic = (gen[·]?) ∧ t.display = (defs[·]?) := by
  simp only [connect] at h
  split at h
  · rename_i ok
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨attached ok.2,ok.1.1,rfl,rfl,rfl⟩
  · contradiction

variable {t : Tape} (h : Certificate t) (c : Completion)
include h

theorem base_iff : Holds t c 490 ↔ c.nullIndex = 67484 := by
  simp [Holds, h.interpretation, h.baseRoot]
  change SameLoc.Address.mk 67484 = SameLoc.Address.mk c.nullIndex ↔ _
  rw [SameLoc.Address.mk.injEq, eq_comm]

theorem max_iff : Holds t c 497 ↔ c.nullIndex = 67484 := by
  simp [Holds, h.interpretation, h.maxRoot]
  change SameLoc.Address.mk 67487 = SameLoc.Address.mk (c.nullIndex + 3) ↔ _
  rw [SameLoc.Address.mk.injEq]
  omega

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Proofs
