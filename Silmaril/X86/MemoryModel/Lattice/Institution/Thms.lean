module

public import Silmaril.X86.MemoryModel.Lattice.Institution.Defs
public import Silmaril.Logic.Institution.Admission.Thms
import Silmaril.Proofs.X86.MemoryModel.Lattice.Institution.Order

@[expose] public section

namespace Silmaril.X86.MemoryModel.Lattice.Checker

open CategoryTheory Silmaril.Logic.Institution Silmaril.X86.MemoryModel.Axiomatic

/-- Moving up the SC–TSO–XL chain only adds allowed executions. -/
theorem admits_mono : Monotone admits := Proofs.X86.MemoryModel.Lattice.Institution.admits_mono

/-- The finite checker lattice maps to admissions in the inclusion direction. -/
def toAdmission : Checker ⥤ Admission.Predicate Exec where
  obj := admits
  map f := homOfLE (admits_mono (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The checker institution is the admission institution restricted to these configurations.
Signature arrows go from weaker to stronger; model reducts go from stronger to weaker. -/
def institution : Inst.{0, 0, 0, 0, 0} where
  Sign := Checkerᵒᵖ
  I := toAdmission.op ⋙ Admission.toRooms Exec

end Silmaril.X86.MemoryModel.Lattice.Checker
