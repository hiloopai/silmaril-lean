module

public import Silmaril.Machine.SQLite.Session.Publication.Defs
public import Silmaril.Formats.Sqlite.Vacuum.Detached.Defs

/-! Pure checks on host reports for one detached VACUUM. File identities
must be supplied in a common domain in which aliases compare equal. -/
@[expose] public section
namespace Silmaril.Machine.SQLite.Session.VacuumInto

open Silmaril.Formats Silmaril.Formats.Sqlite Vacuum Publication

/-- Only the link-count distinction for an otherwise admitted regular file. -/
inductive Links where
  | sqlite | single
  deriving DecidableEq

structure Call (Key : Type) where
  source : Key
  request : Detached.Request
  autocommit : Bool
  links : Links

/-- Observations on opening the requested destination. No prior file
means the host reports creation by this call. -/
structure Opened (Key : Type) where
  path : String
  file : Key
  prior : Option (Key × Nat)
  size : Nat
  links : Nat

/-- Last known destination state. Unknown is distinct from absent. -/
inductive Residue (Key : Type) where
  | unknown | absent | present (file : Key) (size : Nat)
  deriving DecidableEq, Repr

/-- The constructor identifies the phase. No branch orders cleanup. -/
inductive Stop (Key : Type) where
  | statement
  | destination (residue : Residue Key)
  | sourceBusy (opened : Opened Key) (residue : Residue Key)
  | sourceMismatch (residue : Residue Key)
  | preparation (why : Clustered.PrepareFailure) (residue : Residue Key)
  | publicationRefused (why : NotPublished) (residue : Residue Key)
  | unconfirmed

variable {Key : Type} {q : Call Key} {d : Opened Key}

def Eligible (q : Call Key) : Prop :=
  q.autocommit = true ∧ q.request.into?.isSome = true

def preflight (q : Call Key) : Except (Stop Key) (PLift (Eligible q)) :=
  if h : q.autocommit = true ∧ q.request.into?.isSome = true then .ok ⟨h⟩ else .error .statement

def EmptyDestination (q : Call Key) (d : Opened Key) : Prop :=
  q.request.into? = some d.path ∧ d.file ≠ q.source ∧
    (d.prior = none ∨ d.prior = some (d.file, 0)) ∧ d.size = 0 ∧
    d.links > 0 ∧ (q.links = .sqlite ∨ d.links = 1)

instance [DecidableEq Key] (q : Call Key) (d : Opened Key) : Decidable (EmptyDestination q d) := by
  unfold EmptyDestination
  infer_instance

def checkOpen [DecidableEq Key] (ok : Eligible q) (d : Opened Key) :
    Except (Stop Key) (PLift (Eligible q ∧ EmptyDestination q d)) :=
  if h : EmptyDestination q d then .ok ⟨ok, h⟩
  else .error (.destination (.present d.file d.size))

inductive ReadGrant (Key : Type) where
  | busy (residue : Residue Key)
  | granted (file : Key) (bytes : Bytes)

structure Admitted (q : Call Key) (d : Opened Key) where
  eligible : Eligible q
  empty : EmptyDestination q d
  locked : Key
  selected : locked = q.source
  snapshot : Bytes

def admit [DecidableEq Key] (opened : Eligible q ∧ EmptyDestination q d) :
    ReadGrant Key → Except (Stop Key) (Admitted q d)
  | .busy residue => .error (.sourceBusy d residue)
  | .granted file bytes =>
    if h : file = q.source then .ok ⟨opened.1, opened.2, file, h, bytes⟩
    else .error (.sourceMismatch (.present d.file d.size))

abbrev Candidate (a : Admitted q d) (limits : BTree.Wire.Tree.Limits) :=
  Detached.Candidate a.snapshot limits q.request

def prepare (a : Admitted q d) (limits : BTree.Wire.Tree.Limits) :
    Except (Stop Key) (Candidate a limits) :=
  (Detached.prepare a.snapshot limits q.request).mapError
    (fun e => .preparation e (.present d.file d.size))

variable {limits : BTree.Wire.Tree.Limits}

/-- Creation precedes this inner attempt. The baseline is always present. -/
def attempt (a : Admitted q d) (c : Candidate a limits) : Attempt :=
  ⟨d.path, some ByteArray.empty, c.bytes.data⟩

/-- Only completed calls. A missing report cannot be a refusal acknowledgment. -/
structure Receipt (Key : Type) where
  file : Key
  sent : Attempt
  reply : Ack
  entry : Option ByteArray
  after : Option ByteArray
  nextBaseline : Option ByteArray

def Receipt.residue (r : Receipt Key) : Residue Key :=
  match r.after with | none => .absent | some b => .present r.file b.size

def Matches (a : Admitted q d) (c : Candidate a limits) (r : Receipt Key) : Prop :=
  r.file = d.file ∧ r.sent = attempt a c ∧ r.reply.Valid r.sent r.entry r.after r.nextBaseline

instance [DecidableEq Key] (a : Admitted q d) (c : Candidate a limits) (r : Receipt Key) :
    Decidable (Matches a c r) := by
  unfold Matches
  cases r.reply <;> unfold Ack.Valid <;> infer_instance

structure Installed (a : Admitted q d) (c : Candidate a limits) (report : Option (Receipt Key)) where
  receipt : Receipt Key
  reported : report = some receipt
  aligned : Matches a c receipt
  installed : receipt.reply = .installed

def finish [DecidableEq Key] (a : Admitted q d) (c : Candidate a limits)
    (report : Option (Receipt Key)) : Except (Stop Key) (Installed a c report) :=
  match report with
  | none => .error .unconfirmed
  | some r =>
    if h : Matches a c r then
      match hr : r.reply with
      | .installed => .ok ⟨r, rfl, h, hr⟩
      | .refused why => .error (.publicationRefused why r.residue)
    else .error .unconfirmed

/-- Abstract host observations for one invocation. No operation in this
module produces a host view or a lock. -/
structure Host (Key : Type) where
  prior : Option (Key × Nat)
  request : Detached.Request
  selected : Nat → Key
  resolve : Nat → String → Option Key
  image : Nat → Key → Option ByteArray
  shared : Nat → Key → Prop
  exclusive : Nat → Key → Prop

/-- Time zero is destination open. The host must authenticate the open
report, grants, observation interval and receipt. -/
structure Rely (a : Admitted q d) (r : Receipt Key) (h : Host Key)
    (acquired entry done : Nat) : Prop where
  order : acquired ≤ entry ∧ entry ≤ done
  effective : h.request = q.request
  opened : h.prior = d.prior ∧ h.image 0 d.file = some ByteArray.empty
  destination : ∀ t, t ≤ done → h.resolve t d.path = some d.file
  source : ∀ t, acquired ≤ t → t ≤ done → h.selected t = a.locked ∧
    h.shared t a.locked ∧ h.image t a.locked = some a.snapshot.data
  writer : ∀ t, entry ≤ t → t ≤ done → h.exclusive t d.file
  initial : h.image entry d.file = r.entry
  finalImage : h.image done d.file = r.after

end Silmaril.Machine.SQLite.Session.VacuumInto
