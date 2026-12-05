module

public import Silmaril.Cerberus.Bmc.LoadedValues.Defs
import Silmaril.Proofs.Cerberus.Bmc.LoadedValues.Correctness

public section

namespace Silmaril.Cerberus.Bmc.LoadedValues

variable {n : Nat} {τ : Type} [DecidableEq τ]

/-- Generated facts implement the evaluated read-from assertion, including
both guards and the separate write-kind and location tests. -/
theorem checkRead_iff (d : Snapshot n τ) (w : BaseWitness.Witness n)
    (active : Fin n → Bool) (r : Fin n) (h : build d w.kind = some w.value) :
    w.checkRead active r = true ↔ ReadFrom d w active r :=
  Proofs.Cerberus.Bmc.LoadedValues.checkRead_iff d w active r h

theorem buildCandidate_checkRead_iff (d : Snapshot n τ) (c out : ConcreteRC11.Candidate n)
    (h : buildCandidate d c = some out) (active : Fin n → Bool) (r : Fin n) :
    out.witness.checkRead active r = true ↔ ReadFrom d out.witness active r :=
  Proofs.Cerberus.Bmc.LoadedValues.buildCandidate_checkRead_iff d c out h active r

end Silmaril.Cerberus.Bmc.LoadedValues
