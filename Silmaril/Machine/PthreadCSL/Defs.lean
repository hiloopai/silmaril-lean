module

public import Silmaril.SSA.SeparationInstitution.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Thms

/-! # CSL on Sail's nonrecursive mutex handler -/

@[expose] public section

namespace Silmaril.Machine.PthreadCSL

open MemInterface.V2.Sail
open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Logic.Separation (Resource)

variable {T S V : Type}

abbrev Shared (T S V : Type) := S × Mutex.Locks T V

/-- One permanently live key. The resource need not be the backend's byte heap. -/
def bank (R : Resource) (k : Nat) (L : Set R.carrier) (s : Shared T S V) : Set R.carrier :=
  Silmaril.SSA.SeparationInstitution.Mutex.bank R L (s.2.owner k).isSome

variable [DecidableEq T] (vis : Mutex.Visibility T S V) (R : Resource)

/-- Normal successful call. No transition on contention or invalid unlock. -/
def call (t : T) (op : Mutex.Op) : Process R (Shared T S V) Unit :=
  .atomic (fun _ _ => False) (fun s w u v => Mutex.extra vis t op () (t, op) s u ∧ v = w)

def critical (t : T) (k : Nat) (body : Process R (Shared T S V) Unit) :
    Process R (Shared T S V) Unit :=
  (call vis R t (.lock k)).seq (body.seq (call vis R t (.unlock k)))

inductive Request | trylock | lockChecked | unlockChecked
  deriving DecidableEq

inductive Status | ok | busy | deadlock | permission
  deriving DecidableEq

def Request.op (k : Nat) : Request → Mutex.Op
  | .unlockChecked => .unlock k
  | _ => .lock k

/-- Added contract branches. Sail itself supplies only the successful replies. -/
inductive Reply (t : T) (k : Nat) : Request → Shared T S V → Status → Shared T S V → Prop
  | ok {r s u} : Mutex.extra vis t (r.op k) () (t, r.op k) s u → Reply t k r s .ok u
  | busy {s} : s.2.owner k ≠ none → Reply t k .trylock s .busy s
  | deadlock {s} : s.2.owner k = some t → Reply t k .lockChecked s .deadlock s
  | permission {s} : s.2.owner k ≠ some t → Reply t k .unlockChecked s .permission s

def checked (t : T) (k : Nat) (r : Request) : Process R (Shared T S V) Status where
  Control := Option Status
  start := none
  exits c x := c = some x
  fault _ _ _ := False
  step c s w d u v := c = none ∧ v = w ∧ ∃ x, d = some x ∧ Reply vis t k r s x u

def before (L : Set R.carrier) : Request → Set R.carrier
  | .unlockChecked => L
  | _ => {R.unit}

def after (L : Set R.carrier) (r : Request) : Status → Set R.carrier
  | .ok => if r = .unlockChecked then {R.unit} else L
  | _ => before R L r

end Silmaril.Machine.PthreadCSL
