module

public import Silmaril.Machine.ArchFragment.X86.X87State.Memory.Transfer

/-! # Local x87 semantics with an explicit operand address -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.X86 (Word)
open Silmaril.X86.Features (X87)
open Silmaril.X86.Features.Fpu Silmaril.X86.Features.Fpu.X87Ops
open MemInterface.V2.X86 MemInterface.V2.MonadImpl

/-- Memory forms. The two save instructions have no modeled effect in Fpu.exec. -/
inductive MemOp where
  | fld (f : FFmt)
  | fst (f : SFmt)
  | fstp (f : FFmt)
  | fldcw | fnstcw | fnstsw | fldenv | frstor | fnstenv | fnsave
  deriving DecidableEq, Repr

def MemOp.instr (i : MemOp) (m : Silmaril.X86.Ext.Mem) : Instr :=
  match i with
  | .fld f => .fld f m
  | .fst f => .fst f m
  | .fstp f => .fstp f m
  | .fldcw => .fldcw m
  | .fnstcw => .fnstcw m
  | .fnstsw => .fnstsw m
  | .fldenv => .fldenv m
  | .frstor => .frstor m
  | .fnstenv => .fnstenv m
  | .fnsave => .fnsave m

def MemOp.waits : MemOp → Bool
  | .fnstcw | .fnstsw | .fnstenv | .fnsave => false
  | _ => true

def loadFloat (x : X87) (f : FFmt) (v : Nat) : Outcome :=
  let (r, de) := ofMem f v
  let e : Exc := if f = .f80 then {} else { ie := isSNaN80 r, de := de && !isNaN80 r }
  pushLocal x (if f = .f80 then r else execBody.quiet80OfSNaN r) e false

/-- The destination format selects the indefinite or the existing rounded conversion. -/
def floatImage (x : X87) (f : FFmt) : IOut :=
  if empty x 0 then
    match f with
    | .f32 => ⟨ieeeIndefinite 24 8, { ie := true, sf := true }, false, false⟩
    | .f64 => ⟨ieeeIndefinite 53 11, { ie := true, sf := true }, false, false⟩
    | .f80 => ⟨indefinite.toNat, { ie := true, sf := true }, false, false⟩
  else
    match f with
    | .f32 => toIeee .single 8 (rc x) (x.st 0)
    | .f64 => toIeee .double 11 (rc x) (x.st 0)
    | .f80 => ⟨(x.st 0).toNat, {}, false, false⟩

def planStore (x : X87) (f : FFmt) (p : Bool) : Transfer :=
  let r := floatImage x f
  let e := effective x r.exc r.tiny
  match dispose x e true with
  | .deliver =>
    let y := setC1 (raise x e) r.c1
    .write (toLe f.bytes r.bits) (.ok (project (if p then pop y else y)))
  | _ => .done (.ok (project (holdStatus x e)))

/-- 28-byte environment, optionally followed by eight images in logical stack order. -/
def restore (x : X87) (v : Nat) (full : Bool) : State :=
  let sw := (v >>> 32) % 2 ^ 16
  let top := (sw >>> 11) % 8
  let regs : Fin 8 → BitVec 80 := fun p =>
    BitVec.ofNat 80 (v >>> (224 + 80 * ((p.val + 8 - top) % 8)))
  project (loadEnv (if full then { x with regs } else x) (v % 2 ^ 16) sw ((v >>> 64) % 2 ^ 16))

def MemOp.plan (i : MemOp) (s : State) : Transfer :=
  let x := rebuild s
  if i.waits && pendingMF x then .done (.error (.fault (.x87Exception x.status)))
  else match i with
  | .fld f => .read f.bytes (loadFloat x f)
  | .fst f => planStore x f.toF false
  | .fstp f => planStore x f true
  | .fldcw => .read 2 fun v => .ok (project (raise { x with control := normControl v } {}))
  | .fnstcw => .write (toLe 2 x.control.toNat) (.ok s)
  | .fnstsw => .write (toLe 2 x.status.toNat) (.ok s)
  | .fldenv => .read 28 fun v => .ok (restore x v false)
  | .frstor => .read 108 fun v => .ok (restore x v true)
  | .fnstenv | .fnsave => .done (.error .unmodeled)

/-- Effective addresses are supplied by the caller. -/
inductive Op where
  | localOp (i : PureOp)
  | memory (i : MemOp) (address : Word)

def Op.free (i : Op) (s : State) (g : Access := .whole) : Tree :=
  match i with
  | .localOp p => .ret (p.eval s)
  | .memory op a => (op.plan s).lower g a

def Op.evalM {M : Type → Type} [Monad M] [MonadInterface x86Interface M]
    (i : Op) (s : State) (g : Access := .whole) : M Outcome :=
  (i.free s g).interp

/-- Give Regions the pre-instruction local state at a terminal. Handler effects
and exchanges stay in the tree. Only success resumes with the new state. -/
def terminal (s : State) : Outcome → Block.Paths.Outcome State (State × Stop)
  | .ok t => .ok t
  | .error (.fault f) => .error (.fault (s, .fault f))
  | .error .unmodeled => .error (.unsupported (s, .unmodeled))

def Op.region (i : Op) (s : State) (g : Access := .whole) :
    MemInterface.Logged.Regions.Tree x86Interface State (State × Stop) :=
  (i.free s g).bind fun o => .ret (terminal s o)

end Silmaril.Machine.ArchFragment.X87State
