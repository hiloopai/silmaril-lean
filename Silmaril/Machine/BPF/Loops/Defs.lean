module

public import Init

/-!
# Linux v6.18 BPF loop contracts

The observation is a sequence of total body transitions on caller-chosen state.
See [the profile and sources](../../../../docs/projects/bpf/Loops.md).
-/

@[expose] public section

namespace Silmaril.Machine.BPF.Loops

variable {α κ ν μ σ Q : Type}

/-- The UAPI callback profile admits exactly 0 (continue) and 1 (stop). -/
inductive Control where
  | more
  | stop
  deriving DecidableEq, Repr

def Control.code : Control → UInt64
  | .more => 0
  | .stop => 1

abbrev Body (α σ : Type) := α → σ → Control × σ

/-- The stopping visit, including its state changes, counts. -/
structure Run (σ : Type) where
  visits : Nat
  control : Control
  state : σ
  deriving DecidableEq, Repr

/-- Execute a straight-line sequence with an exit after each copy of the body. -/
def walk (f : Body α σ) : List α → Nat → σ → Run σ
  | [], seen, s => ⟨seen, .more, s⟩
  | x :: xs, seen, s =>
    match f x s with
    | (.stop, t) => ⟨seen + 1, .stop, t⟩
    | (.more, t) => walk f xs (seen + 1) t

/-- A counted back edge. The remaining trip count decreases on continuation. -/
def counted (f : Body Nat σ) : Nat → Nat → Nat → σ → Run σ
  | 0, _, seen, s => ⟨seen, .more, s⟩
  | n + 1, i, seen, s =>
    match f i s with
    | (.stop, t) => ⟨seen + 1, .stop, t⟩
    | (.more, t) => counted f n (i + 1) (seen + 1) t

def bounded (f : Body Nat σ) (n : Nat) (s : σ) : Run σ :=
  counted f n 0 0 s

/-- A state-dependent loop. A false guard (`step s = none`) takes no
visit. Fuel counts guard evaluations and includes the final false test. -/
def guarded (step : σ → Option (Control × σ)) : Nat → Nat → σ → Option (Run σ)
  | 0, _, _ => none
  | fuel + 1, seen, s =>
    match step s with
    | none => some ⟨seen, .more, s⟩
    | some (.stop, t) => some ⟨seen + 1, .stop, t⟩
    | some (.more, t) => guarded step fuel (seen + 1) t

def maxLoops : Nat := 8388608

/-- Signed Linux helper result and the state visible after the call. -/
structure Reply (σ : Type) where
  rc : Int
  state : σ
  deriving DecidableEq, Repr

def Run.reply (r : Run σ) : Reply σ := ⟨r.visits, r.state⟩

/-- Helper 181. Flags take precedence over the inclusive trip-count limit. -/
def bpfLoop (n : UInt32) (flags : UInt64) (f : Body UInt64 σ) (s : σ) : Reply σ :=
  if flags ≠ 0 then ⟨-22, s⟩
  else if n.toNat > maxLoops then ⟨-7, s⟩
  else (bounded (fun i => f (UInt64.ofNat i)) n.toNat s).reply

/-- Helper 164 on a supported map. The caller supplies the traversal order and
the current CPU's values. A value may itself be a handle into the threaded state. -/
def bpfForEachMapElem (map : μ) (entries : List (κ × ν)) (flags : UInt64)
    (f : μ → κ → ν → σ → Control × σ) (s : σ) : Reply σ :=
  if flags ≠ 0 then ⟨-22, s⟩
  else (walk (fun kv => f map kv.1 kv.2) entries 0 s).reply

/-! ## Open-coded iterators -/

/-- A NULL observation transitions to a sticky drained state. -/
abbrev Next (Q α : Type) := Q → Option (α × Q)

inductive Slot (Q : Type) where
  | free
  | active (q : Q)
  | drained
  deriving DecidableEq, Repr

/-- Outer `none` denotes an invalid operation on a slot. -/
def Slot.new (slot : Slot Q) (q : Q) : Option (Slot Q) :=
  match slot with
  | .free => some (.active q)
  | _ => none

def Slot.next (slot : Slot Q) (pull : Next Q α) : Option (Option α × Slot Q) :=
  match slot with
  | .free => none
  | .drained => some (none, .drained)
  | .active q =>
    match pull q with
    | none => some (none, .drained)
    | some (x, q') => some (some x, .active q')

def Slot.destroy : Slot Q → Option (Slot Q)
  | .free => none
  | .active _ | .drained => some .free

/-- Execute next/body transitions through cleanup. Fuel counts next calls,
including the terminal NULL. Timeout and invalid operations give no completed run. -/
def drive (pull : Next Q α) (f : Body α σ) :
    Nat → Nat → Slot Q → σ → Option (Run σ × Slot Q)
  | 0, _, _, _ => none
  | fuel + 1, seen, slot, s =>
    match slot.next pull with
    | none => none
    | some (none, last) => last.destroy.map (fun done => (⟨seen, .more, s⟩, done))
    | some (some x, rest) =>
      match f x s with
      | (.stop, t) => rest.destroy.map (fun done => (⟨seen + 1, .stop, t⟩, done))
      | (.more, t) => drive pull f fuel (seen + 1) rest t

/-- A sufficient progress assumption independent of the body invariant. -/
def Decreases (pull : Next Q α) (rank : Q → Nat) : Prop :=
  ∀ q x q', pull q = some (x, q') → rank q' < rank q

/-- A snapshot or a lazily computed span. Numeric construction is constant space. -/
inductive Cursor (α : Type) where
  | items (xs : List α)
  | span (get : Nat → α) (offset count : Nat)

def Cursor.pull : Next (Cursor α) α
  | .items [] | .span _ _ 0 => none
  | .items (x :: xs) => some (x, .items xs)
  | .span get i (n + 1) => some (get i, .span get (i + 1) n)

def Cursor.size : Cursor α → Nat
  | .items xs => xs.length
  | .span _ _ n => n

def Cursor.view : Cursor α → List α
  | .items xs => xs
  | .span get i n => (List.range' i n).map get

structure Created (α : Type) where
  rc : Int
  cursor : Cursor α

/-- Construction failure still creates a live iterator requiring destruction. -/
def Created.empty (rc : Int) : Created α := ⟨rc, .items []⟩

/-- Signed 32-bit endpoints, widened difference, exclusive upper bound.
The observable integer is the dereferenced value. -/
def numNew (lo hi : Int32) : Created Int :=
  let width := (hi.toInt - lo.toInt).toNat
  if lo.toInt > hi.toInt then .empty (-22)
  else if width > maxLoops then .empty (-7)
  else ⟨0, .span (fun i => lo.toInt + i) 0 width⟩

/-- Numeric kfunc cursor under wrapping signed-int arithmetic. NULL and the
kernel's cleared (0,0) state are observed as a drained slot. -/
structure NumState where
  cur : Int32
  limit : Int32
  deriving DecidableEq, Repr

def numInit (lo hi : Int32) : NumState :=
  if (numNew lo hi).rc = 0 then ⟨lo - 1, hi⟩ else ⟨0, 0⟩

def numPull (q : NumState) : Option (Int × NumState) :=
  let v := q.cur + 1
  if v.toInt ≥ q.limit.toInt then none else some (v.toInt, ⟨v, q.limit⟩)

/-- Increasing set-bit positions in a copy of logical u64 words, low bit first. -/
def bitPositions (words : Array UInt64) : List Nat :=
  (List.range (64 * words.size)).filter fun i =>
    (words.getD (i / 64) 0).toNat.testBit (i % 64)

/-- Snapshot profile with successful allocation and copying. -/
def bitsNew (words : Array UInt64) : Created Nat :=
  if words.size = 0 then .empty (-22)
  else if words.size > 511 then .empty (-7)
  else ⟨0, .items (bitPositions words)⟩

/-- The first task and the remaining __next_thread chain in traversal order. -/
structure TaskChain (α : Type) where
  first : α
  rest : List α

def TaskChain.tasks (chain : TaskChain α) : List α := chain.first :: chain.rest

/-- Stable task topology. System traversal starts at init_task. For flag 2,
the caller supplies the chain starting at the requested task. -/
def taskNew (init : TaskChain α) (others : List (TaskChain α))
    (target : Option (TaskChain α)) (flags : UInt32) : Created α :=
  if flags = 0 then ⟨0, .items ((init :: others).map TaskChain.first)⟩
  else if flags = 1 then ⟨0, .items ((init :: others).flatMap TaskChain.tasks)⟩
  else if flags = 2 then
    match target with
    | some chain => ⟨0, .items chain.tasks⟩
    | none => .empty (-22)
  else .empty (-22)

/-- Value semantics of the libbpf scope, including break. The constructor's
return code is ignored. The theorem header relates this to slot operations. -/
def bpfForEach (it : Created α) (f : Body α σ) (s : σ) : Run σ :=
  match it.cursor with
  | .items xs => walk f xs 0 s
  | .span get i n => counted (fun k => f (get k)) n i 0 s

def bpfFor (lo hi : Int32) (f : Body Int σ) (s : σ) : Run σ :=
  bpfForEach (numNew lo hi) f s

def bpfRepeat (n : Int32) (f : σ → Control × σ) (s : σ) : Run σ :=
  bpfFor 0 n (fun _ => f) s

/-! ## Iterator programs on a task-style seq_file target -/

inductive Decision where
  | accept
  | retry
  deriving DecidableEq, Repr

def Decision.showRc : Decision → Int
  | .accept => 0
  | .retry => -11

structure Session (α : Type) where
  id : UInt64
  seqNum : UInt64
  pending : List α
  finished : Bool
  deriving DecidableEq, Repr

def Session.start (id : UInt64) (xs : List α) : Session α := ⟨id, 0, xs, false⟩

/-- The last callback sees NULL and the last valid sequence number (initially 0). -/
abbrev Program (α σ : Type) :=
  UInt64 → UInt64 → Option α → σ → Decision × List UInt8 × σ

structure Tick (α σ : Type) where
  session : Session α
  rc : Int
  output : List UInt8
  state : σ
  deriving DecidableEq, Repr

/-- One logical show or stop, assuming no output overflow. Retry discards this
show's bytes and keeps its other effects. Task seq_stop ignores the return code. -/
def tick (p : Program α σ) (q : Session α) (s : σ) : Tick α σ :=
  if q.finished then ⟨q, 0, [], s⟩
  else
    match q.pending with
    | [] =>
      let (_, bytes, t) := p q.id q.seqNum none s
      ⟨{ q with finished := true }, 0, bytes, t⟩
    | x :: xs =>
      let (d, bytes, t) := p q.id q.seqNum (some x) s
      match d with
      | .retry => ⟨q, d.showRc, [], t⟩
      | .accept =>
        let seq := if xs.isEmpty then q.seqNum else q.seqNum + 1
        ⟨{ q with pending := xs, seqNum := seq }, 0, bytes, t⟩

def Session.remaining (q : Session α) : Nat :=
  if q.finished then 0 else q.pending.length + 1

/-- Observe progress and program effects after a number of logical attempts.
Output bytes are observed separately in `tick`. -/
def attempts (p : Program α σ) : Nat → Session α → σ → Session α × σ
  | 0, q, s => (q, s)
  | k + 1, q, s =>
    let t := tick p q s
    attempts p k t.session t.state

end Silmaril.Machine.BPF.Loops
