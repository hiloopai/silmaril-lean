module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Check
import Silmaril.Logic.ACL2.Standard.FixedLayout.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.SystemByteRead

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead

attribute [local irreducible] AddIp.canonical

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
theorem addresses_one_equation (bindings : Bindings)
    (atZero : ∀ address access state, bindings.addresses (integer 0) address access state = noAddresses state)
    (address access state : Object) :
    addressesAtOne bindings.translate address access state =
      evalAddresses bindings (integer 1) address access state := by
  change addressesAtOne bindings.translate address access state =
    if (integer 1).zp = nil then
      if AddIp.canonical address = nil then ofList [truth, nil, state]
      else
        let translated := bindings.translate address access state
        let flag := (integer 0).mvNth translated
        let physical := (integer 1).mvNth translated
        let next := (integer 2).mvNth translated
        if flag = nil then
          let rest := bindings.addresses ((integer (-1)).binaryAdd (integer 1))
            ((integer 1).binaryAdd address) access next
          let restFlag := (integer 0).mvNth rest
          let restAddresses := (integer 1).mvNth rest
          let restState := (integer 2).mvNth rest
          ofList [restFlag, if restFlag = nil then physical.cons restAddresses else nil, restState]
        else ofList [flag, nil, next]
    else noAddresses state
  have positive : (integer 1).zp = nil := by decide +kernel
  have pred : (integer (-1)).binaryAdd (integer 1) = integer 0 := by decide +kernel
  rw [ite_eq_left positive]
  by_cases canonical : AddIp.canonical address = nil
  · simp only [addressesAtOne, canonical, ite_true]
  · simp only [addressesAtOne, ite_eq_right canonical, pred, atZero]
    by_cases translated : (integer 0).mvNth (bindings.translate address access state) = nil
    · simp only [translated, ite_true, Object.mvNth_eq_readAt, Object.natRank_integer, noAddresses]
      rfl
    · simp only [ite_eq_right translated]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.SystemByteRead
