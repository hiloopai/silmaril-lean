module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.AndElim

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim

open Silmaril.Logic.Smt

/-- Generic conjunction elimination, independent of the proof capture. -/
theorem operand_sound {v : SE → Bool} {xs : List SE} {i : Nat} {t : SE}
    (h : eval v (conjunction xs) = true) (atOperand : xs[i]? = some t) : eval v t = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.AndElim.operand_sound h atOperand

/-- An accepted edge derives its exact Boolean conclusion from the checked
asserted parent under the installed-input assumptions. No other proof step
or root of the native proof is checked here. -/
theorem validate_sound {dag asserted edge : ByteArray} (h : validate dag asserted edge = true) :
    ∃ p a e, decodeLinked true dag = some p ∧ Asserted.decode asserted = some a ∧ decode edge = some e ∧
      ∀ v, Asserted.InputsTrue p (eval v) → ∃ t, Asserted.boolTerm p e.conclusion = some t ∧ eval v t = true :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.AndElim.validate_sound h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim
