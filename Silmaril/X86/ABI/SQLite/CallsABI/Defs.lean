module

public import Silmaril.SSA.SQLite.CallsABI.Thms
public import Silmaril.X86.ABI.SysV.Thms
public import Silmaril.X86.ABI.Linux.Thms

/-! # Lowering typed call sites to the native x86-64 ABI models

SysV uses fixed scalar prototypes. Signedness does not affect the observed
bits. The Linux path consults the native syscall catalogue. Neither decoder
executes the callee or infers pointer validity from the register packet.
-/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.X64

open Silmaril.X86 (Word Reg)
open Silmaril.X86.ABI
open Silmaril.Machine.SystemV.Abi

structure Bindings where
  local? : String → Option Word
  foreign? : String → Option Word

def Bindings.address? (links : Bindings) : Target → Option Word
  | .local name => links.local? name
  | .foreign name => links.foreign? name
  | .indirect address => some address
  | .syscall _ => none

def sysvTy : Ty → SysV.Ty
  | .i8 => .scalar (.integer .char .signed)
  | .i16 => .scalar (.integer .short .signed)
  | .i32 => .int
  | .i64 => .scalar (.integer .long .signed)
  | .ptr => .pointer

def sysvSig (s : Sig) : SysV.Signature :=
  { named := s.params.map sysvTy, result := s.result.map sysvTy }

def pack : (t : Ty) → t.Val → (sysvTy t).Value
  | .i8, x | .i16, x | .i32, x | .i64, x | .ptr, x => x

def unpack : (t : Ty) → (sysvTy t).Value → t.Val
  | .i8, x | .i16, x | .i32, x | .i64, x | .ptr, x => x

def packArgs : (ts : List Ty) → Vals ts → SysV.Values (ts.map sysvTy)
  | [], _ => ()
  | t :: ts, (x, xs) => (pack t x, packArgs ts xs)

def unpackArgs : (ts : List Ty) → SysV.Values (ts.map sysvTy) → Vals ts
  | [], _ => ()
  | t :: ts, (x, xs) => (unpack t x, unpackArgs ts xs)

def packRet : (o : Option Ty) → Result o → SysV.ResultType (o.map sysvTy)
  | none, _ => ()
  | some t, x => pack t x

def unpackRet : (o : Option Ty) → SysV.ResultType (o.map sysvTy) → Result o
  | none, _ => ()
  | some t, x => unpack t x

def sysvArgs (s : Sig) (a : s.Args) : SysV.Arguments (sysvSig s) :=
  ⟨packArgs s.params a, ()⟩

def sysvRet (s : Sig) (r : s.Ret) : SysV.ReturnValue (sysvSig s) :=
  ⟨packRet s.result r⟩

/-- No active union arms are required to decode scalars. -/
def tag : (t : Ty) → (sysvTy t).shape.Tags
  | .i8 | .i16 | .i32 | .i64 | .ptr => ()

def argTags : (ts : List Ty) → SysV.Tags (ts.map sysvTy)
  | [] => ()
  | t :: ts => (tag t, argTags ts)

def retTags : (o : Option Ty) → SysV.ResultTags (o.map sysvTy)
  | none => ()
  | some t => tag t

variable {env : Env}

/-- Read an actual entry/return pair at the resolved target. The native
pre/postconditions separately enforce stack, saved state and memory framing. -/
def observeSysV? (site : Site env) (links : Bindings) (call : Ffi.Call) (final : Ffi.State) :
    Option (site.decl.sig.Args × site.decl.sig.Ret) := do
  guard (site.decl.abi == .sysv64 && links.address? site.decl.target == some call.entry &&
    call.initial.machine.core.rip == call.entry && final.machine.core.rip == call.exit)
  let s := site.decl.sig
  let a ← SysV.readArguments (sysvSig s) call (argTags s.params) ()
  let r ← SysV.readReturn (sysvSig s) call final (retTags s.result)
  return (unpackArgs s.params a.named, unpackRet s.result r.value)

/-- RSP has its own post-RET equation under SysV. Linux here covers only
an ordinary return with no separate context-changing effects. -/
def clobber (abi : ABI) (r : Reg) : Bool :=
  match abi with
  | .sysv64 => SysV.mayClobber (.gp r)
  | .linux64 => r == .rax || Linux.Entry.syscall.clobbers.contains r

/-- Decide equality of typed packets without comparing any handler functions. -/
def eqArgs : (ts : List Ty) → DecidableEq (Vals ts)
  | [] => inferInstanceAs (DecidableEq Unit)
  | t :: ts =>
    letI := eqArgs ts
    inferInstanceAs (DecidableEq (BitVec t.width × Vals ts))

def eqRet : (o : Option Ty) → DecidableEq (Result o)
  | none => inferInstanceAs (DecidableEq Unit)
  | some t => inferInstanceAs (DecidableEq (BitVec t.width))

/-- Compare a decoded packet with the expected arguments and the exact
trace, result and post-state of a finite summary. This checks one return.
The caller must justify the observation and ABI frame independently. -/
def agrees {W E : Type} [DecidableEq E] [DecidableEq W] (s : Sig) (f : Summary s W E)
    (a : s.Args) (w : W) (tr : List E) (w' : W) (obs : Option (s.Args × s.Ret)) : Bool :=
  letI := eqArgs s.params
  letI := eqRet s.result
  match obs with
  | none => false
  | some (actual, r) => decide (actual = a ∧ f a w = some (tr, r, w'))

end Silmaril.SSA.SQLite.CallsABI.X64
