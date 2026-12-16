module

public import Silmaril.Machine.MachineIR.External.Defs
public import Silmaril.SSA.SQLite.CallsABI.Defs

/-! Share the per-function call allowlist and contract language. The
monitor is a particular partial interpretation of fixed SysV prototypes.
A symbol name alone authorizes no operation. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Profiles
open Silmaril.SSA.SQLite
open Silmaril.X86 (Word)

/-- Scalar ABI of a monitored GNU/Linux LP64 import. Pointer obligations
are separate. pthread_t is an unsigned long in this build. -/
def prototype (sym : External.Symbol) : CallsABI.Decl :=
  let sig : CallsABI.Sig := match sym with
    | .malloc => ⟨[.i64], some .ptr⟩
    | .realloc => ⟨[.ptr, .i64], some .ptr⟩
    | .free => ⟨[.ptr], none⟩
    | .attrInit | .attrDestroy | .lock | .trylock | .unlock | .destroy => ⟨[.ptr], some .i32⟩
    | .attrType => ⟨[.ptr, .i32], some .i32⟩
    | .init => ⟨[.ptr, .ptr], some .i32⟩
    | .create => ⟨[.ptr, .ptr, .ptr, .ptr], some .i32⟩
    | .join => ⟨[.i64, .ptr], some .i32⟩
    | .memcpy | .memmove => ⟨[.ptr, .ptr, .i64], some .ptr⟩
    | .memset => ⟨[.ptr, .i32, .i64], some .ptr⟩
    | .memcmp => ⟨[.ptr, .ptr, .i64], some .i32⟩
    | .strlen => ⟨[.ptr], some .i64⟩
  ⟨.foreign sym.linkName, .sysv64, sig⟩

/-- Read the significant bits, rejecting a missing register. -/
def readArgs (s : State) : (ts : List CallsABI.Ty) → List X86.Reg → Option (CallsABI.Vals ts)
  | [], _ => some ()
  | _ :: _, [] => none
  | t :: ts, r :: rs => (readArgs s ts rs).map fun vs => ((s.cpu.core.read r).setWidth t.width, vs)

def readReply (s : State) : (ty : Option CallsABI.Ty) → CallsABI.Result ty
  | none => ()
  | some t => (s.cpu.core.read .rax).setWidth t.width

abbrev Boundary := External.World × State
abbrev Interaction := External.Symbol × Nat × External.Event

/-- An observed, completed foreign transfer. No local call, syscall,
indirect target or other foreign symbol has a return in this model. -/
def monitor (resolve : Word → Option External.Symbol) (hidden : State → Nat → Prop)
    (handle : Option Word) : CallsABI.Model Boundary Interaction :=
  fun d => {
    pre := fun args before => readArgs before.2 d.sig.params X86.sysv64.intArgRegs = some args
    post := fun _ before tr reply after =>
      ∃ sym who ev, d = prototype sym ∧ tr = [(sym, who, ev)] ∧
        reply = readReply after.2 d.sig.result ∧
        External.Lift resolve (hidden before.2) handle before.1 before.2 after.2 sym who ev after.1 }

/-- Machine state immediately after the tail jump. -/
def atLock (bias : Word) (s : State) : State :=
  { s with cpu := { s.cpu with core := { s.cpu.core with rip := bias + 0xfae0 } } }

end Silmaril.Machine.MachineIR.Profiles
