module

public import Silmaril.Machine.MemInterface.V2.Sail.Visible.Thms

/-!
# Plain accesses and race undefined behavior on Sail V2

The observation is a finite visible instruction word, final control and byte
memory. Until the first fault all replies must come from the chosen machine.
The fault itself is at issue, before the racing request receives a reply.
See [the contract](../RaceUB.md) for the observation contract.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB

open Silmaril.X86.MemoryModel.Tso
open Control V2.X86

variable {T Q S E : Type}

/-- Mutex names and thread names are disjoint from each other and from byte addresses. -/
inductive Channel (T : Type) where
  | thread (t : T)
  | mutex (name : Nat)
  deriving DecidableEq, Repr

inductive Sync (T : Type) where
  | acquire (name : Nat)
  | release (name : Nat)
  | spawn (child : T)
  | finish
  | join (child : T)
  deriving DecidableEq, Repr

/-- The one extra direction of information flow at a successful synchronization. -/
def Sync.edge (t : T) : Sync T → Channel T × Channel T
  | .acquire k => (.mutex k, .thread t)
  | .release k => (.thread t, .mutex k)
  | .spawn u => (.thread t, .thread u)
  | .finish => (.thread t, .thread t)
  | .join u => (.thread u, .thread t)

inductive Action (T : Type) where
  | mem (e : XEvent T)
  | sync (t : T) (op : Sync T)
  deriving DecidableEq, Repr

/-- A temporal path may stay on a channel or traverse this operation's edge. -/
def Pass (src : Channel T) (a : Action T) (dst : Channel T) : Prop :=
  src = dst ∨ ∃ t op, a = .sync t op ∧ op.edge t = (src, dst)

/-- Strict happens-before between two different occurrences, in trace order.
`between` contains exactly the actions strictly between the two accesses. -/
def HB (earlier : XEvent T) (between : List (Action T)) (later : XEvent T) : Prop :=
  Execution Pass (.thread earlier.thread) between (.thread later.thread)

inductive Policy where
  | conflict
  | writesOnly
  deriving DecidableEq, Repr

/-- The half-open byte interval of an ordinary access. Other events have no plain bytes. -/
def span : XEvent T → Nat × Nat
  | .load _ a bs | .store _ a bs => (a, a + bs.length)
  | .rmw .. | .fence .. => (0, 0)

def Covers (e : XEvent T) (x : Nat) : Prop :=
  (span e).1 ≤ x ∧ x < (span e).2

def writes : XEvent T → Bool
  | .store .. => true
  | _ => false

def Policy.matches (p : Policy) (e f : XEvent T) : Bool :=
  match p with
  | .conflict => writes e || writes f
  | .writesOnly => writes e && writes f

def conflicts (p : Policy) (e f : XEvent T) : Bool :=
  p.matches e f && decide (max (span e).1 (span f).1 < min (span e).2 (span f).2)

/-- Keep each occurrence separately, even when the command and reply repeat. -/
structure Mark (T : Type) where
  event : XEvent T
  seen : Channel T → Bool

abbrev History (T : Type) := List (Mark T)

variable [DecidableEq T]

def Mark.start (e : XEvent T) : Mark T :=
  ⟨e, fun c => decide (c = .thread e.thread)⟩

def Mark.advance (m : Mark T) : Action T → Mark T
  | .mem _ => m
  | .sync t op =>
    let (src, dst) := op.edge t
    ⟨m.event, fun c => m.seen c || (decide (c = dst) && m.seen src)⟩

def record (h : History T) : Action T → History T
  | .mem e => Mark.start e :: h
  | .sync t op => h.map (·.advance (.sync t op))

def detects (p : Policy) (h : History T) : Action T → Bool
  | .mem e => h.any fun m => conflicts p m.event e && !(m.seen (.thread e.thread))
  | .sync .. => false

/-- A successful check of every access, from a given history. -/
def clean (p : Policy) (h : History T) : List (Action T) → Bool
  | [] => true
  | a :: rest => !detects p h a && clean p (record h a) rest

/-- The control prefix ends with an offered request. Its last reply is only
a witness that control can issue that request. Every *earlier* reply is checked. -/
def Fault (L : Cslib.LTS Q (Tick T E)) (act : E → Action T) (p : Policy)
    (step : S → E → S → Prop) (q : Q) (s : S) : Prop :=
  ∃ pre e q' v, Visible.Runs L q (pre ++ [e]) q' ∧ Execution step s pre v ∧
    clean p [] (pre.map act) = true ∧ detects p ((pre.map act).foldl record []) (act e) = true

/-- Whole-program UB. A reachable fault removes all restrictions on the observation.
Otherwise control and memory must agree on the same checked word. -/
def Accepts (L : Cslib.LTS Q (Tick T E)) (act : E → Action T) (p : Policy)
    (step : S → E → S → Prop) (memory : S → Mem)
    (q q' : Q) (s : S) (es : List E) (u : Mem) : Prop :=
  Fault L act p step q s ∨
    (Visible.Runs L q es q' ∧ clean p [] (es.map act) = true ∧
      ∃ v, Execution step s es v ∧ memory v = u)

/-- SC is the defined semantics of plain requests. Use `.conflict` for
read/write as well as write/write races. MFENCE supplies no cross-thread HB. -/
def Runs (p : Policy) (P : Program x86Interface T Q) (q q' : Q)
    (m : Mem) (es : List (XEvent T)) (u : Mem) : Prop :=
  Accepts P.schedule Action.mem p SCStep id q q' m es u

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB
