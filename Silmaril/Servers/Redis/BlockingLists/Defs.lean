module

public import Silmaril.Servers.Redis.Data.Lists.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.BlockingLists

open Data (Limits Response)
open Data.Lists (Side)

/-- Monotonic milliseconds with room for any admitted relative timeout in signed LP64. -/
abbrev Time := Fin (2 ^ 63 - 60_000)

structure Pop where
  side : Side
  first : Key
  more : List Key := []
  /-- Decoded whole seconds. Zero denotes no deadline. -/
  seconds : Fin 61 := 0
  deriving DecidableEq, Repr

def Pop.keys (request : Pop) : List Key := request.first :: request.more

def Pop.deadline (request : Pop) (now : Time) : Option Nat :=
  if request.seconds.val = 0 then none else some (now.val + 1000 * request.seconds.val)

def Pop.command (request : Pop) (key : Key) : Data.Lists.Request :=
  match request.side with
  | .left => .inl (.lpop key)
  | .right => .inr (.rpop key none)

/-- Find the first existing key. In the list-only profile every existing key is ready.
A wrong-type key cannot be skipped to reach a later list. -/
def Pop.firstPresent (request : Pop) (store : Data.Store) : Option Key :=
  request.keys.find? fun key => (store key).isSome

structure Push where
  side : Side
  key : Key
  first : Bytes
  more : List Bytes := []
  deriving DecidableEq, Repr

def Push.command (request : Push) : Data.Lists.Request :=
  match request.side with
  | .left => .inl (.lpush request.key request.first request.more)
  | .right => .inr (.rpush request.key request.first request.more)

abbrev Pushes := List (Nat × Push)

def pushSchedule (pushes : Pushes) : List (Nat × Data.Lists.Request) :=
  pushes.map fun (id, request) => (id, request.command)

structure Waiter where
  id : Nat
  client : Nat
  request : Pop
  deadline : Option Nat
  deriving DecidableEq, Repr

def Waiter.watches (waiter : Waiter) (key : Key) : Bool :=
  waiter.request.keys.contains key

structure Scheduler where
  store : Data.Store
  now : Time := 0
  nextId : Nat := 0
  waiting : List Waiter := []
  ready : List Key := []

/-- One logical DB containing only absent keys and nonempty lists. -/
def Scheduler.initial (lists : Key → Option (Bytes × List Bytes)) (now : Time := 0) : Scheduler :=
  { store := fun key => (lists key).map fun (head, tail) => .list head tail
    now }

def Scheduler.clientWaiter (s : Scheduler) (client : Nat) : Option Waiter :=
  s.waiting.find? fun waiter => waiter.client == client

/-- Filtering a single registration order gives each key's FIFO. Repeated argv keys still
give a single registration on that key. -/
def Scheduler.readyWaiter (s : Scheduler) (key : Key) : Option Waiter :=
  match s.store key with
  | some (.list ..) => s.waiting.find? fun waiter => waiter.watches key
  | _ => none

def Scheduler.remove (s : Scheduler) (id : Nat) : List Waiter :=
  s.waiting.filter fun waiter => waiter.id != id

def Scheduler.due (s : Scheduler) : List Waiter :=
  s.waiting.filter fun waiter => waiter.deadline.any fun deadline => deadline < s.now.val

/-- In a push-only unit, only the first creation of a missing key can signal plain list
waiters. Later pushes to an existing list do not signal this blocking type. -/
def Scheduler.signals (s : Scheduler) (pushes : Pushes) : List Key :=
  ((pushes.map fun entry => entry.2.key).filter fun key =>
    (s.store key).isNone && (s.waiting.any fun waiter => waiter.watches key)).eraseDups

abbrev DataOp := State.Op Data.Lists.Request Response

def Scheduler.runPushes (s : Scheduler) (pushes : Pushes) : List DataOp × Data.Store :=
  Data.Lists.run Limits.default s.store (pushSchedule pushes)

inductive Event where
  | pushed (log : List DataOp)
  | parked (id client : Nat)
  /-- The trigger is absent for an immediate pop and may differ from the popped key. -/
  | popped (id client : Nat) (request : Pop) (trigger : Option Key) (key : Key) (item : Bytes)
  | timeout (id client : Nat)
  /-- CLIENT UNBLOCK ERROR. The caller gets 1 for some and 0 for none. The target gets
  UNBLOCKED only in the former case. -/
  | cancel (client target : Nat) (id : Option Nat)
  | clock (now : Time)
  | dropReady (key : Key)
  deriving Repr

def Event.completionId : Event → Option Nat
  | .popped id .. | .timeout id _ => some id
  | .cancel _ _ id => id
  | _ => none

/-- Logical RESP2 reply for success and natural timeout. Cancellation has its own event. -/
def Event.popReply : Event → Option Data.Reply
  | .popped _ _ _ _ key item => some (.array [.bulk key, .bulk item])
  | .timeout .. => some .nullArray
  | _ => none

def Event.dataLog : Event → List DataOp
  | .pushed log => log
  | _ => []

def Event.noPop : Event → Prop
  | .popped .. => False
  | _ => True

/-- A top-level push or a nonempty push-only EXEC runs its entire data schedule before
entering the ready phase. While the ready queue is nonempty only wake and dropReady can run.
The next top-level action may run before or after a timeout poll. Only polls with at most
one due waiter are in this profile; an empty poll is omitted. -/
inductive Step : Scheduler → Event → Scheduler → Prop where
  | push (s : Scheduler) (client : Nat) (pushes : Pushes)
      (idle : s.ready = []) (free : s.clientWaiter client = none) (nonempty : pushes ≠ []) :
      Step s (.pushed (s.runPushes pushes).1)
        { s with store := (s.runPushes pushes).2, ready := s.signals pushes }
  | park (s : Scheduler) (client : Nat) (request : Pop)
      (idle : s.ready = []) (free : s.clientWaiter client = none)
      (missing : request.firstPresent s.store = none) :
      Step s (.parked s.nextId client)
        { s with
          nextId := s.nextId + 1
          waiting := s.waiting ++ [⟨s.nextId, client, request, request.deadline s.now⟩] }
  | immediate (s : Scheduler) (client : Nat) (request : Pop) (key : Key) (item : Bytes)
      (next : Data.Store) (idle : s.ready = []) (free : s.clientWaiter client = none)
      (selected : request.firstPresent s.store = some key)
      (popped : Data.Lists.atomic Limits.default s.store (request.command key) (.ok (.bulk item)) next) :
      Step s (.popped s.nextId client request none key item)
        { s with store := next, nextId := s.nextId + 1 }
  | wake (s : Scheduler) (trigger : Key) (rest : List Key) (waiter : Waiter)
      (key : Key) (item : Bytes) (next : Data.Store)
      (front : s.ready = trigger :: rest) (first : s.readyWaiter trigger = some waiter)
      (selected : waiter.request.firstPresent s.store = some key)
      (popped : Data.Lists.atomic Limits.default s.store (waiter.request.command key)
        (.ok (.bulk item)) next) :
      Step s (.popped waiter.id waiter.client waiter.request (some trigger) key item)
        { s with store := next, waiting := s.remove waiter.id }
  | dropReady (s : Scheduler) (trigger : Key) (rest : List Key)
      (front : s.ready = trigger :: rest) (finished : s.readyWaiter trigger = none) :
      Step s (.dropReady trigger) { s with ready := rest }
  | clock (s : Scheduler) (now : Time) (idle : s.ready = []) (monotone : s.now.val ≤ now.val) :
      Step s (.clock now) { s with now }
  | timeout (s : Scheduler) (waiter : Waiter) (idle : s.ready = []) (due : s.due = [waiter]) :
      Step s (.timeout waiter.id waiter.client) { s with waiting := s.remove waiter.id }
  | cancel (s : Scheduler) (client target : Nat) (idle : s.ready = [])
      (free : s.clientWaiter client = none) :
      Step s (.cancel client target ((s.clientWaiter target).map Waiter.id))
        { s with waiting := (s.clientWaiter target).elim s.waiting fun pending => s.remove pending.id }

inductive Steps : Scheduler → List Event → Scheduler → Prop where
  | nil (s : Scheduler) : Steps s [] s
  | cons {s mid next : Scheduler} {event : Event} {rest : List Event} :
      Step s event mid → Steps mid rest next → Steps s (event :: rest) next

end Silmaril.Servers.Redis.BlockingLists

end
