module

public import Silmaril.Cerberus.Bmc.Preexec.Defs
public import Silmaril.Cerberus.Bmc.Preexec.Thms

@[expose] public section

namespace Silmaril.Tests.Cerberus.BmcPreexec

open Silmaril.Cerberus.Bmc.Preexec

abbrev V := Bool × Bool

def g0 : Guard V := fun v => v.1
def g1 : Guard V := fun v => v.2
def gBoth : Guard V := guardAnd g0 g1

def init : Action V := ⟨0, .pos, fun _ => true, "init"⟩
def branch : Action V := ⟨1, .pos, g0, "branch"⟩
def nested : Action V := ⟨2, .neg, g1, "nested"⟩

def p : Preexecution V :=
  { initialActions := [init]
    actions := [branch, nested]
    po := [(1, 2)]
    asw := [(0, 1)]
    addr := [(0, 2)]
    data := [(1, 0)]
    ctrl := [(2, 0)] }

example : ([.po, .asw, .addr, .data, .ctrl].map p.rawEdges) =
    [[(1, 2)], [(0, 1)], [(0, 2)], [(1, 0)], [(2, 0)]] := rfl

example : idsUnique p := by simp [idsUnique, ids, allActions, p, init, branch, nested]
example : (guardPreexec g1 p).initialActions = [init] := by rfl
example : ids (guardPreexec g1 p) = ids p := guardPreexec_ids g1 p
example : activeB (guardPreexec g1 p) (true, false) 1 = false := by decide
example : activeB (guardPreexec g1 p) (true, true) 1 = true := by decide
example : activeB (guardPreexec g1 p) (true, false) 0 = true := by decide
example : activeB (guardPreexec g1 p) (false, true) 1 = false := by decide
example : guardedB (guardPreexec g1 p) (p.rawEdges .po) (true, false) 1 2 = false := by decide
example : guardedB (guardPreexec g1 p) (p.rawEdges .po) (true, true) 1 2 = true := by decide
example : (guardAction g1 (guardAction g0 branch)).guard (true, true) = true := by decide
example : (guardAction g1 (guardAction g0 branch)).guard (false, true) = false := by decide
example : diagnosticB (guardPreexec g1 p) (p.rawEdges .po) (true, false) (fun _ => true) = [] :=
  by decide
example : diagnosticB (guardPreexec g1 p) (p.rawEdges .po) (true, true) (fun _ => true) = [(1, 2)] :=
  by decide

-- Both endpoints are active, but hiding either one removes the edge from the diagnostic.
example : diagnosticB (guardPreexec g1 p) (p.rawEdges .po) (true, true) (· != 1) = [] := by decide
example : diagnosticB (guardPreexec g1 p) (p.rawEdges .po) (true, true) (· != 2) = [] := by decide

-- This intermediate view can retain an initial endpoint, unlike the reported relation.
example : diagnosticB (guardPreexec g1 p) (p.rawEdges .asw) (true, true) (fun _ => true) = [(0, 1)] :=
  by decide

end Silmaril.Tests.Cerberus.BmcPreexec
