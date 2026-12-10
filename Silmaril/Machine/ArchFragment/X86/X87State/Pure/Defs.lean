module

public import Silmaril.Machine.ArchFragment.X86.X87State.Defs
public import Silmaril.Machine.ArchFragment.X86.Defs

/-! # State-local instructions, without fetch, retirement or memory -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.X86.Features (X87 Fault Result)
open Silmaril.X86.Features.Fpu Silmaril.X86.Features.Fpu.X87Ops

/-- Neither case carries a successor. Unmodeled behavior leaves the continuation open. -/
inductive Stop where
  | fault (reason : Fault)
  | unmodeled
  deriving DecidableEq, Repr

abbrev Outcome := Except Stop State

/-- Only instructions whose operands and effects are local to x87. -/
inductive PureOp where
  | fchs | fninit | fnclex | fwait | fincstp | fdecstp
  | fldSt (i : Fin 8)
  | fstSt (i : Fin 8) (pop : Bool)
  | arithSt0 (op : Arith) (i : Fin 8)
  | arithSti (op : Arith) (i : Fin 8) (pop : Bool)
  deriving DecidableEq, Repr

def PureOp.instr : PureOp → Instr
  | .fchs => .nullary .fchs
  | .fninit => .nullary .fninit
  | .fnclex => .nullary .fnclex
  | .fwait => .nullary .fwait
  | .fincstp => .nullary .fincstp
  | .fdecstp => .nullary .fdecstp
  | .fldSt i => .fldSt i
  | .fstSt i p => .fstSt i p
  | .arithSt0 op i => .arithSt0 op i
  | .arithSti op i p => .arithSti op i p

/-- Lift the established register fragment, including its pending-exception check. -/
def signChange (x : X87) : Outcome :=
  match X86.fchsX87 x with
  | .ok y => .ok (project y)
  | .error f => .error (.fault f)

/-- The local part of pushValue. Source underflow wins over overflow for C1.
FLD of a narrow denormal can push even when DE is unmasked. -/
def pushLocal (x : X87) (v : BitVec 80) (e : Exc) (deHolds : Bool) : Outcome :=
  if !empty x 7 then
    let overflow : Exc := { ie := true, sf := true }
    let y := match dispose x overflow false with
      | .deliver => raise (push x indefinite) overflow
      | _ => holdStatus x overflow
    .ok (project (setC1 y (!e.sf)))
  else
    match dispose x (if deHolds then e else { e with de := false }) false with
    | .deliver => .ok (project (setC1 (raise (push x v) e) false))
    | .hold => .ok (project (holdStatus x e))
    | .unmodeled => .error .unmodeled

def finishLocal (x : X87) (dst : Fin 8) (o : Out) (p : Bool) : Outcome :=
  let e := effective x o.exc o.tiny
  match dispose x e false with
  | .hold => .ok (project (holdStatus x e))
  | .unmodeled => .error .unmodeled
  | .deliver =>
    let y := setC1 (raise (writeSt x dst o.value) e) o.c1
    .ok (project (if p then pop y else y))

def arithLocal (x : X87) (op : Arith) (dst src : Fin 8) (p : Bool) : Outcome :=
  match precision x with
  | none => .error .unmodeled
  | some pc =>
    let o := if empty x dst || empty x src then underflowOut
      else op.eval pc (rc x) (x.st dst) (x.st src) false
    finishLocal x dst o p

def PureOp.eval (i : PureOp) (s : State) : Outcome :=
  let x := rebuild s
  if i.instr.waits && pendingMF x then .error (.fault (.x87Exception x.status))
  else match i with
  | .fchs => signChange x
  | .fninit => .ok (project x.init)
  | .fnclex => .ok (project (setStatus x (x.status &&& 0x7F00)))
  | .fwait => .ok s
  | .fincstp => .ok (project (setC1 (x.setTop (x.top + 1)) false))
  | .fdecstp => .ok (project (setC1 (x.setTop (x.top - 1)) false))
  | .fldSt j =>
    if empty x j then pushLocal x indefinite { ie := true, sf := true } true
    else pushLocal x (x.st j) {} true
  | .fstSt j p =>
    finishLocal x j (if empty x 0 then underflowOut else ⟨x.st 0, {}, false, false⟩) p
  | .arithSt0 op j => arithLocal x op 0 j false
  | .arithSti op j p => arithLocal x op j 0 p

/-- CPU context enters only at retirement. A hold retires with updated status. -/
def commit (cpu : Silmaril.X86.Features.State) (len : Nat) (mem : Silmaril.Process.Memory) :
    Outcome → Result
  | .ok s => .retired ((install cpu s).advance len) mem
  | .error (.fault f) => .fault f
  | .error .unmodeled => .unmodeled

end Silmaril.Machine.ArchFragment.X87State
