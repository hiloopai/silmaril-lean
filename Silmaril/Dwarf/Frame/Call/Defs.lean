module

public import Silmaril.Dwarf.Frame.Encoding.Defs
public import Silmaril.Dwarf.Frame.Scalar.Defs

/-! # Compare unwind metadata with a recorded call and caller state -/

@[expose] public section
namespace Silmaril.Dwarf.Frame

/-- Evidence for a call that resumes immediately after its instruction.
The instruction extent, callee entry, ABI return column and expected caller
state are supplied independently of the unwind data. -/
structure CallSite where
  address : Nat
  size : Nat
  target : Nat
  returnReg : Nat
  cfa : Nat
  registers : List (Nat × Nat)
  deriving DecidableEq, Repr

def CallSite.snapshot (site : CallSite) : Snapshot :=
  ⟨site.cfa, site.address + site.size, site.registers⟩

def CallSite.InRange (site : CallSite) (w : Width) : Prop :=
  0 < site.size ∧ site.address + site.size < w.limit ∧ site.target < w.limit

instance (site : CallSite) (w : Width) : Decidable (site.InRange w) :=
  inferInstanceAs (Decidable (0 < site.size ∧ site.address + site.size < w.limit ∧
    site.target < w.limit))

inductive CallError where
  | invalidExtent
  | wrongTarget (expected actual : Nat)
  | wrongReturnColumn (expected actual : Nat)
  | frame (reason : CheckError)
  deriving DecidableEq, Repr

/-- For repeated observations, reuse the linked section. This profile
requires the covering FDE to begin at the recorded callee entry. -/
def DebugFrame.checkCall (s : DebugFrame) (site : CallSite) (pc : Nat) (m : Machine)
    (eval : Evaluator := rejectExpressions) : Except CallError Unit :=
  if site.InRange m.width then
    match s.covering pc with
    | [] => .error (.frame .uncovered)
    | [d] =>
      if d.fde.start ≠ site.target then .error (.wrongTarget site.target d.fde.start)
      else if d.fde.cie.returnReg ≠ site.returnReg then
        .error (.wrongReturnColumn site.returnReg d.fde.cie.returnReg)
      else (Frame.validateAt d.table pc m site.snapshot eval).mapError .frame
    | _ => .error (.frame .ambiguous)
  else .error .invalidExtent

/-- A property of the selected program and observations, independent of
its compiled rows. No ISA decoding or execution is assumed by this relation. -/
def DebugFrame.CorrectCall (s : DebugFrame) (site : CallSite) (pc : Nat) (m : Machine)
    (eval : Evaluator := rejectExpressions) : Prop :=
  site.InRange m.width ∧ ∃ d, s.covering pc = [d] ∧ d.fde.start = site.target ∧
    d.fde.cie.returnReg = site.returnReg ∧ d.fde.CorrectAt pc m site.snapshot eval

/-- Keep section errors separate from unsupported call geometry, absent
observations and wrong recovered values. -/
def validateCall (e : Wire.Endian) (bytes : ByteArray) (site : CallSite)
    (pc : Nat) (m : Machine) (legacyWidth : Option Width := none) :
    Except DecodeError (Except CallError Unit) :=
  (decodeFrame e bytes legacyWidth).map fun s => s.checkCall site pc m (scalarEvaluator e)

end Silmaril.Dwarf.Frame
