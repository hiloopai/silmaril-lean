module

public import Silmaril.SSA.PowersetComparison.UnitAction.Defs

import Silmaril.Proofs.SSA.PowersetComparison.UnitAction

/-! A new countermodel for the control rules of Neel Krishnaswami's
powerset calculus, §7.4 C3. -/

public section

namespace Silmaril.SSA.PowersetComparison.UnitAction

open _root_.SSA SSA.SepAlg AssertionPowerset Silmaril.Relational.UB

variable {H : Type} [SepAlg H]

/-- A unit action preserving the empty part can only return unchanged
or have no returns, independently at each whole heap. -/
theorem repeat_eq (c : Beh H Unit) (h : Triple {emp} c (fun _ => {emp})) :
    seq c (fun _ => c) = c :=
  Proofs.repeat_eq c h

variable (c : Beh State Unit)

theorem valid_ret : (spec (ret ())).Valid :=
  Proofs.valid_ret

/-- Both typings are independent of the chosen implementation. -/
theorem typed :
    (spec c).Typed once (fun _ _ => {emp}) (fun _ _ => {emp}) ∧
    (spec c).Typed twice (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  Proofs.typed c

/-- The equation holds for every implementation of this specification. -/
theorem equivalent (ok : (spec c).Valid) :
    (spec c).Equivalent once twice (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  Proofs.equivalent c ok

/-- Both terms are typable. No derivation exists by the control rules,
even using simulation, arbitrary predicates, frames and intermediate fixes. -/
theorem not_proves :
    ¬ (spec c).Proves (spec c).noSchemas false once twice (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  Proofs.not_proves c

end Silmaril.SSA.PowersetComparison.UnitAction
