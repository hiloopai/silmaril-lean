module

import Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Thms
import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Thms
import Lean

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead

example : Source.observations.all (fun (address, access, state, translated, addresses, result) =>
    let translate := fun _ _ _ => translated
    let observe := fun addrs next => ofList [addrs, next]
    decide (addressesAtOne translate address access state = addresses ∧
      systemAtOne translate observe address access state = result)) = true := by decide +kernel

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``addresses_zero_equation, ``addresses_one_equation, ``finish_equation,
    ``system_one_equation, ``AddIp.canonical_equation, ``AddIp.signedByte48_equation]
  for declaration in declarations do
    for axiomName in ← Lean.collectAxioms declaration do
      unless allowed.contains axiomName do
        throwError "{declaration} depends on unapproved axiom {axiomName}"
  Lean.logInfo m!"ACL2 RB system-view continuation: audited {declarations.size} declarations"
