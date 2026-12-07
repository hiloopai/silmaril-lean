module

import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Defs

namespace Silmaril.Tests.Cerberus.BmcGenericExtraction

open Silmaril.Cerberus.Bmc
open Cat ConcreteRC11 GenericExtraction Preexec

private def p : Preexecution Unit :=
  { initialActions := [⟨41, .pos, fun _ => true, "init"⟩]
    actions := [⟨92, .pos, fun _ => true, "read"⟩]
    po := []
    asw := []
    addr := []
    data := []
    ctrl := [] }

private def c : Candidate 2 :=
  { event := fun a => if a == 0 then ⟨.initial, .store .na⟩ else ⟨.ordinary 5, .load .na⟩
    sameLoc := fun _ _ => true
    rfInv := fun _ => 0
    coClock := fun a => Int.ofNat a.val
    value := ⟨fun _ => false, fun _ _ => false, fun _ => true, fun _ => none, fun _ _ => true⟩ }

private def extractionSummary (r : Except Error Outcome) :
    Option (BlockingFootprint × PreexecView × WitnessView × List (BaseRel × Edges) ×
      List (String × Edges) × Bool) :=
  match r with
  | .ok (.execution e) => some (e.blocking, e.preexec, e.witness,
      e.derived.filterMap (fun (out, es) => match out with
        | .prim r => some (r, es)
        | .ref _ => none), e.ub, e.raceFree)
  | _ => none

-- A selected initial RF is positive in the source blocking footprint. It and
-- the initial action are absent from the reported witness and preexecution.
#guard extractionSummary (extract p () c false) == some
  (⟨[41, 92], [(41, 92)], []⟩, ⟨[⟨92, 5, .load .na⟩], [5], [], []⟩, ⟨[], [], []⟩,
   [(.addr, []), (.data, [])], [("race", [])], true)

private def memop : Candidate 2 :=
  { c with event := fun a => if a == 1 then ⟨.ordinary 5, .memop⟩ else c.event a }
private def inactive : Preexecution Unit :=
  { p with actions := p.actions.map fun a => { a with guard := fun _ => false } }

example : (footprint p () memop false).guardTrue = [41] := by decide
example : (footprint p () memop true).guardTrue = [41, 92] := by decide
example : (footprint inactive () memop true).guardTrue = [41] := by decide

private def ordinary : Preexecution Unit :=
  { p with initialActions := [], actions := p.initialActions ++ p.actions }
private def ordinaryC (t : Nat) : Candidate 2 :=
  { c with
    event := fun a => if a == 0 then ⟨.ordinary t, .store .na⟩ else c.event a
    coClock := fun a => Int.ofNat a.val + 1 }

private def ordinaryDeps : Preexecution Unit :=
  { ordinary with addr := [(41, 92)], data := [(92, 41)] }

-- Reported UB is not consistency failure: the raw RF survives in both views.
#guard extractionSummary (extract ordinary () (ordinaryC 6) false) == some
  (⟨[41, 92], [(41, 92)], []⟩, ⟨[⟨41, 6, .store .na⟩, ⟨92, 5, .load .na⟩], [6, 5], [], []⟩,
   ⟨[(41, 92)], [], []⟩, [(.addr, []), (.data, [])], [("race", [(41, 92), (92, 41)])], false)

-- Coherence is also raw and positive in the footprint; the reported name is mo.
private def twoStores : Candidate 2 :=
  { ordinaryC 5 with event := fun _ => ⟨.ordinary 5, .store .na⟩ }
#guard extractionSummary (extract ordinary () twoStores false) == some
  (⟨[41, 92], [], [(41, 92)]⟩, ⟨[⟨41, 5, .store .na⟩, ⟨92, 5, .store .na⟩], [5], [], []⟩,
   ⟨[], [(41, 92)], []⟩, [(.addr, []), (.data, [])], [("race", [])], true)

-- A raw po edge becomes the reported sb; a reverse po edge makes an sb/RF
-- cycle and must never yield an execution view.
#guard extractionSummary (extract { ordinary with po := [(41, 92)] } () (ordinaryC 5) false) == some
  (⟨[41, 92], [(41, 92)], []⟩, ⟨[⟨41, 5, .store .na⟩, ⟨92, 5, .load .na⟩], [5], [(41, 92)], []⟩,
   ⟨[(41, 92)], [], []⟩, [(.addr, []), (.data, [])], [("race", [])], true)
#guard match extract { ordinary with po := [(92, 41)] } () (ordinaryC 5) false with
  | .ok .inconsistent => true
  | _ => false

-- Classification keeps CAT inconsistency separate from a consistent report with UB.
#guard match ConcreteRC11.run { ordinary with po := [(92, 41)] } () (ordinaryC 5) false with
  | .ok result => result.classification == .inconsistent
  | _ => false
#guard match ConcreteRC11.run ordinary () (ordinaryC 6) false with
  | .ok result => result.classification == .undefined
  | _ => false

private def ordinaryReport : Report 2 :=
  ((RC11.program.run ((ordinaryC 6).envForRC11 ordinaryDeps () false)).toOption).getD
    ⟨[], [], [], fun _ _ => false⟩

#guard extractionSummary (extract ordinaryDeps () (ordinaryC 6) false) == some
  (⟨[41, 92], [(41, 92)], []⟩,
   ⟨[⟨41, 6, .store .na⟩, ⟨92, 5, .load .na⟩], [6, 5], [], []⟩,
   ⟨[(41, 92)], [], []⟩,
   [(.addr, [(41, 92)]), (.data, [(92, 41)])],
   [("race", [(41, 92), (92, 41)])], false)

example : ∃ view, extract ordinaryDeps () (ordinaryC 6) false = .ok (.execution view) ∧
    view.derived = [(.prim .addr, [(41, 92)]), (.prim .data, [(92, 41)])] := by
  exact extract_derived_eq ordinaryDeps () (ordinaryC 6) false ordinaryReport rfl rfl rfl rfl

end Silmaril.Tests.Cerberus.BmcGenericExtraction
