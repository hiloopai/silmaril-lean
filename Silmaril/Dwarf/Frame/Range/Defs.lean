module

public import Silmaril.Dwarf.Frame.Call.Defs
public import Silmaril.Dwarf.Frame.Eh.Defs

/-! # Validate every address of a complete frame description -/

@[expose] public section
namespace Silmaril.Dwarf.Frame

/-- The machine state before an instruction applies throughout its encoding.
A client may also supply longer intervals with a constant observation. -/
structure Interval where
  lo : Nat
  hi : Nat
  machine : Machine

inductive RangeError where
  | extent (start stop : Nat)
  | boundary (expected actual : Nat)
  | emptyInterval (pc : Nat)
  | failed (pc : Nat) (cause : CallError)
  deriving DecidableEq, Repr

namespace Range

/-- Visit every byte, including possible mid-instruction CFI changes. -/
def checkBytes (s : DebugFrame) (site : CallSite) (m : Machine) (eval : Evaluator) :
    Nat → Nat → Except RangeError Unit
  | _, 0 => .ok ()
  | pc, n + 1 =>
    match s.checkCall site pc m eval with
    | .error why => .error (.failed pc why)
    | .ok () => checkBytes s site m eval (pc + 1) n

def checkIntervals (s : DebugFrame) (site : CallSite) (stop : Nat) (eval : Evaluator) :
    Nat → List Interval → Except RangeError Unit
  | pc, [] => if pc = stop then .ok () else .error (.boundary stop pc)
  | pc, i :: rest =>
    if pc ≠ i.lo then .error (.boundary pc i.lo)
    else if i.hi ≤ pc then .error (.emptyInterval pc)
    else if stop < i.hi then .error (.boundary stop i.hi)
    else (checkBytes s site i.machine eval pc (i.hi - pc)).bind fun _ =>
      checkIntervals s site stop eval i.hi rest

/-- Contiguous, nonempty observations ending at stop. Every byte in a
piece must recover the caller via the original CFI program. -/
inductive Covers (s : DebugFrame) (site : CallSite) (eval : Evaluator) (stop : Nat) :
    Nat → List Interval → Prop where
  | done : Covers s site eval stop stop []
  | next {i rest} (positive : i.lo < i.hi) (within : i.hi ≤ stop)
      (each : ∀ pc, i.lo ≤ pc → pc < i.hi → s.CorrectCall site pc i.machine eval)
      (tail : Covers s site eval stop i.hi rest) : Covers s site eval stop i.lo (i :: rest)

end Range

/-- Require the independently supplied extent to agree with a single FDE.
Reject gaps, duplicates, overlaps, shortened traces and empty ranges. -/
def DebugFrame.checkRange (s : DebugFrame) (site : CallSite) (stop : Nat)
    (states : List Interval) (eval : Evaluator := rejectExpressions) : Except RangeError Unit :=
  match s.covering site.target with
  | [d] =>
    if d.fde.start = site.target ∧ site.target < stop ∧ d.fde.stop = stop then
      Range.checkIntervals s site stop eval site.target states
    else .error (.extent site.target stop)
  | [] => .error (.failed site.target (.frame .uncovered))
  | _ => .error (.failed site.target (.frame .ambiguous))

def DebugFrame.CorrectRange (s : DebugFrame) (site : CallSite) (stop : Nat)
    (states : List Interval) (eval : Evaluator := rejectExpressions) : Prop :=
  (∃ d, s.covering site.target = [d] ∧ d.fde.start = site.target ∧
    site.target < stop ∧ d.fde.stop = stop) ∧ Range.Covers s site eval stop site.target states

def Eh.validateRange (src : Eh.Source) (site : CallSite) (stop : Nat) (states : List Interval) :
    Except Eh.Fault (Except RangeError Unit) :=
  (Eh.decode src).map fun s => s.checkRange site stop states (scalarEvaluator .little)

end Silmaril.Dwarf.Frame
