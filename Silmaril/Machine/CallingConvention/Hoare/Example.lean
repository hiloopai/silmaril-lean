module

public import Silmaril.Machine.CallingConvention.Hoare.Thms

/-!
# A small machine with a stack link and two kinds of early exit

The argument register also holds the result. The prologue copies the
link into a temporary and allocates two cells. The epilogue releases
the frame, pops four cells and jumps to the temporary.
-/

@[expose] public section

namespace Silmaril.Machine.CallingConvention.Hoare.Example

open Silmaril.Logic.Hoare
open Typed
open Fragment (Kernel Behavior)

inductive Reg where
  | value | saved | sp | link
  deriving DecidableEq

structure State where
  value : Nat
  saved : Nat
  stack : Nat
  link : Nat
  pc : Nat
  mem : Nat → Option Nat

def cc : CallingConvention Reg where
  intArgRegs := [.value]
  intRetRegs := [.value]
  calleeSaved := [.saved]
  stackPointer := .sp
  stackAlign := 8
  entryResidue := 4
  redZone := 0
  shadowSpace := 0
  stackArgSlot := 4
  returnAddress := .onStack 0
  linkSize := 4

def view : View State Reg Nat Nat where
  reg s
    | .value => s.value
    | .saved => s.saved
    | .sp => s.stack
    | .link => s.link
  address := id
  pc := State.pc
  mem := State.mem
  loadLink m addr := m addr

inductive Label where
  | error | cancel

def Payload : Label → Type
  | .error => Nat
  | .cancel => Unit

abbrev Escape := Sigma Payload

/-- Even if the scratch set includes the saved register, the
preservation obligation takes priority. -/
def policy : Policy State Reg Escape where
  frameBytes _ := 2
  clobber _ r := r = .link ∨ r = .saved
  write _ _ := False
  escape _ e := e.fst = .error

inductive Stage where
  | callee | localState | caller

abbrev states (_ : Stage) := State
abbrev P := Kernel.program states Escape
abbrev M := Kernel.semantics states Escape
abbrev Body := P.Code .localState .localState
abbrev F := Typed.Program.plain Body

def enter (s : State) : State :=
  { s with stack := s.stack - 2, link := (s.mem s.stack).getD 0 }

def finish (s : State) : State :=
  { s with stack := s.stack + 6, pc := s.link }

instance algebra : Function.Algebra F P cc where
  src _ := .callee
  resume _ := .caller
  plan body := ⟨.localState, .localState, Kernel.next enter, body, Kernel.next finish⟩

abbrev D : Function.Boundary algebra M := boundary algebra M.eval cc view policy
abbrev C := D.convention
abbrev L := Typed.logicFor F C
abbrev Caller := Input cc State Nat
abbrev Output := Result cc Nat Nat ⊕ Escape

def initial (n : Nat) : State :=
  ⟨n, 9, 12, 0, 24, fun i => if i = 12 then some 48 else none⟩

def ghost (n : Nat) : Caller := input cc view (initial n)

def callers (n : Nat) : Set Caller := {ghost n}

def inc (s : State) : State := { s with value := s.value + 1 }

def increment : Body := Kernel.next inc
def corruptLink : Body := Kernel.next (fun s => { s with link := 0 })
def corruptSaved : Body := Kernel.next (fun s => { s with saved := 0 })
def raise (e : Escape) : Body := Kernel.leave (fun _ => e)
def sequel : P.Code .caller .caller := Kernel.next inc

def spec (g : Caller) : Output → Prop
  | .inl r => r.values ⟨0, by decide⟩ = g.args ⟨0, by decide⟩ + 1
  | .inr _ => False

def after : M.Post .callee .caller :=
  fun x => {z | ∃ y, z = .inl y ∧ y.value = x.value + 2 ∧ y.pc = 48 ∧ y.saved = x.saved}

def error (n : Nat) : Escape := ⟨.error, n⟩
def cancel : Escape := ⟨.cancel, ()⟩

/-- The usual descriptor sanity checks allow this residue even
though it cannot be the result of pushing four from an aligned stack. -/
def misaligned : CallingConvention Reg := { cc with stackAlign := 16 }

def call (f : Body) := Function.realize algebra (i := ()) (o := ()) f

def followed (f : Body) := Function.callThen algebra (i := ()) (o := ()) f sequel

/-- Begin before the call. The synthetic caller installs its link and
passes twice its original value as the argument. -/
def callerState (n : Nat) : State := ⟨n, 9, 16, 0, 44, fun _ => none⟩

def setup (s : State) : State :=
  { s with
    value := 2 * s.value, stack := s.stack - 4, pc := 24
    mem := fun i => if i = s.stack - 4 then some (s.pc + 4) else s.mem i }

def fromCaller : P.Code .caller .caller :=
  Fragment.Algebra.seq (Kernel.next setup) (followed increment)

def callerPost : M.Post .caller .caller :=
  fun s => {z | ∃ t, z = .inl t ∧ t.value = 2 * s.value + 2 ∧ t.pc = s.pc + 4 ∧ t.saved = s.saved}

end Silmaril.Machine.CallingConvention.Hoare.Example
