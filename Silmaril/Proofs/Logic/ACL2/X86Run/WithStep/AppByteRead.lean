module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Check
import Silmaril.Logic.ACL2.Standard.FixedLayout.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AppByteRead

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep
open Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead

attribute [local irreducible] AddIp.canonical PeripheralClock.readByte Object.binaryLogior Object.ash

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
theorem one_equation (recur : Read)
    (atZero : ∀ address access state, recur (integer 0) address access state = emptyRead state)
    (address access state : Object) :
    one address state = evalRb1 recur (integer 1) address access state := by
  change one address state =
    if (integer 1).zp = nil then
      if AddIp.canonical address = nil then ofList [rb1Tag, integer 0, state]
      else
        let first := rvm address state
        let flag := (integer 0).mvNth first
        let next := (integer 2).mvNth first
        if flag = nil then
          let rest := recur ((integer (-1)).binaryAdd (integer 1))
            ((integer 1).binaryAdd address) access next
          let value := ((integer 1).mvNth first).binaryLogior
            (((integer 1).mvNth rest).ash (integer 8))
          ofList [(integer 0).mvNth rest, value, (integer 2).mvNth rest]
        else ofList [flag, integer 0, next]
    else emptyRead state
  have positive : (integer 1).zp = nil := by decide +kernel
  have pred : (integer (-1)).binaryAdd (integer 1) = integer 0 := by decide +kernel
  rw [ite_eq_left positive]
  by_cases canonical : AddIp.canonical address = nil
  · simp only [one, canonical, ite_true]
  · simp only [one, rvm, ite_eq_right canonical, pred, atZero]
    have ashZero : (integer 0).ash (integer 8) = integer 0 := by decide +kernel
    simp only [Object.mvNth_eq_readAt, Object.natRank_integer, emptyRead]
    let byte := PeripheralClock.readByte (n48 address) state
    change ofList [nil, byte.binaryLogior (integer 0), state] =
      (if nil = nil then ofList [nil, byte.binaryLogior ((integer 0).ash (integer 8)), state]
       else ofList [nil, integer 0, state])
    rw [ite_eq_left rfl, ashZero]

attribute [local irreducible] evalRb1

theorem selectView_equation (address access state system : Object) :
    selectView address state system = evalRbOne address access state system := by
  change (if appView state = nil then system else one address state) =
    (if appView state = nil then system else evalRb1 zeroBinding (integer 1) address access state)
  exact congrArg (fun result => if appView state = nil then system else result)
    (one_equation zeroBinding (fun _ _ _ => rfl) address access state)

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AppByteRead
