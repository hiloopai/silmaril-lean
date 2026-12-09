module

import Silmaril.Cerberus.Bmc.ConcreteRC11.Thms
meta import Silmaril.Cerberus.Bmc.ConcreteRC11.Defs

namespace Silmaril.Tests.Cerberus.BmcConcreteRC11

open Silmaril.Cerberus.Bmc
open Preexec Cat ConcreteRC11

private def p : Preexecution Unit :=
  { initialActions := []
    actions := [⟨73, .pos, fun _ => true, "store"⟩, ⟨92, .pos, fun _ => true, "load"⟩]
    po := []
    asw := []
    addr := []
    data := []
    ctrl := [] }

private def candidate (readThread : Nat) : Candidate 2 :=
  { event := fun a => if a == 0 then ⟨.ordinary 1, .store .na⟩ else ⟨.ordinary readThread, .load .na⟩
    sameLoc := fun _ _ => true
    rfInv := fun _ => 0
    coClock := fun a => Int.ofNat a.val + 1
    value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩ }

private def pInit : Preexecution Unit :=
  { p with initialActions := p.actions.take 1, actions := p.actions.drop 1 }

private def withInitial : Candidate 2 :=
  { candidate 2 with
    event := fun a => if a == 0 then ⟨.initial, .store .na⟩ else (candidate 2).event a
    coClock := fun a => Int.ofNat a.val }

-- Explicit memory-order membership: consume is atomic but is not acquire.
example : (Event.mk (.ordinary 1) (.load .consume)).inSet .a = true := by decide
example : (Event.mk (.ordinary 1) (.load .consume)).inSet .acq = false := by decide
example : (Event.mk (.ordinary 1) .kill).inSet .na = true := by decide
example : (Event.mk (.ordinary 1) (.fence .seqCst)).inSet .f = true := by decide
example : (Event.mk (.ordinary 1) (.rmw .acqRel)).inSet .m = true := by decide

private def η (tid : Nat) : Env 2 := (candidate tid).envForRC11 p () false
private def ηInit : Env 2 := withInitial.envForRC11 pInit () false
example : ηInit.baseSet .i 0 = true := by decide
example : ηInit.visible 0 = false := by decide
example : ηInit.active 0 = true := by decide
example : (η 2).baseRel .rfe 0 1 = true := by decide
example : (η 1).baseRel .rfe 0 1 = false := by decide
example : (η 1).baseRel .rfi 0 1 = true := by decide

private def withMemop : Candidate 2 :=
  { candidate 1 with event := fun a => if a == 1 then ⟨.ordinary 1, .memop⟩ else (candidate 1).event a }
private def memopEnv (display : Bool) : Env 2 := withMemop.envForRC11 p () display
example : (memopEnv false).active 1 = true := by decide
example : (memopEnv false).visible 1 = false := by decide
example : (memopEnv true).visible 1 = true := by decide

private def summary (p : Preexecution Unit) (c : Candidate (ids p).length) :
    Option (Classification × List (String × Edges) × Bool) :=
  match run p () c false with
  | .error _ => none
  | .ok result =>
    match result with
    | .checked report => some (result.classification,
        report.ub.map (fun (s, pairs) => (s, projectEdges p pairs)),
        -- Initial vertices still participate in the pinned program's `sb` and `hb`.
        (vertices (ids p).length).any fun a => (c.event a).thread == .initial &&
          (vertices (ids p).length).any fun b => report.hb a b)
    | _ => some (result.classification, [], false)

-- The witness passes in both cases; thread equality and order distinguish
-- a consistent result with a reported race from an accepted result.
#guard summary p (candidate 2) == some (.undefined, [("race", [(73, 92), (92, 73)])], false)
#guard summary { p with po := [(73, 92)] } (candidate 1) ==
  some (.accepted, [("race", [])], false)
#guard summary pInit withInitial == some (.accepted, [("race", [])], true)

-- Reversing po makes an sb;rf cycle, distinct from an invalid base witness.
#guard summary { p with po := [(92, 73)] } (candidate 1) ==
  some (.inconsistent, [("race", [])], false)
#guard summary p { candidate 2 with rfInv := fun a => a } == some (.witnessRejected, [], false)
#guard summary p withInitial == some (.partitionMismatch, [], false)

end Silmaril.Tests.Cerberus.BmcConcreteRC11
