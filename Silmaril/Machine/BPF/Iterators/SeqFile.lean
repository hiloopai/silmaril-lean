module

public import Silmaril.Machine.BPF.Iterators.OpenCoded

/-! Logical seq_file callback positions after target-specific enumeration.
A session is one stable traversal. Read boundaries require a separate resume check. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Iterators

open Loops
variable {α σ : Type}

inductive Target where
  | task | taskFile | taskVma | cgroup | dmabuf | kmemCache | ksym
  | bpfMap | bpfMapElem | bpfProg | bpfLink | sockmap | bpfSkStorageMap
  | tcp | udp | unix | netlink | ipv6Route
  deriving DecidableEq, Repr

structure SeqConfig extends Config where
  kallsyms : Bool := false
  net : Bool := false
  procFs : Bool := false
  inet : Bool := false
  unix : Bool := false
  ipv6Builtin : Bool := false

def Target.enabled (t : Target) (c : SeqConfig) : Bool :=
  c.bpfSyscall && match t with
    | .cgroup => c.cgroups
    | .dmabuf => c.dmaSharedBuffer
    | .ksym => c.kallsyms
    | .sockmap | .bpfSkStorageMap => c.net
    | .tcp | .udp => c.net && c.procFs && c.inet
    | .unix => c.net && c.procFs && c.unix
    | .ipv6Route => c.net && c.procFs && c.inet && c.ipv6Builtin
    | .netlink => c.net && c.procFs
    | _ => true

def Target.resched : Target → Bool
  | .task | .taskFile | .taskVma | .cgroup | .dmabuf | .kmemCache | .ksym => true
  | _ => false

/-- Generic checks after decoding link info, before allocation or target attachment. -/
def Target.attachRc (t : Target) (registered sleepable : Bool) : Int :=
  if !registered then -2 else if sleepable && !t.resched then -22 else 0

inductive Selection where
  | all | tid (id : UInt32) | tgid (id : UInt32)
  deriving DecidableEq, Repr

/-- The resolver supplies the PID in the active namespace or the pidfd errno. -/
def taskSelect (tid pid fd : UInt32) (resolve : UInt32 → Except Int UInt32) :
    Except Int Selection :=
  if tid ≠ 0 then
    if pid ≠ 0 ∨ fd ≠ 0 then .error (-22) else .ok (.tid tid)
  else if pid ≠ 0 then
    if fd ≠ 0 then .error (-22) else .ok (.tgid pid)
  else if fd ≠ 0 then (resolve fd).map Selection.tgid
  else .ok .all

/-- The resolver uses the default hierarchy root when both selectors are zero. -/
def cgroupSelect (order fd : UInt32) (id : UInt64)
    (resolve : UInt32 → UInt64 → Except Int (Css α)) : Except Int (List α) :=
  if order < 1 ∨ order > 4 ∨ (fd ≠ 0 ∧ id ≠ 0) then .error (-22)
  else (resolve fd id).map fun root =>
    if order = 1 then [root.value] else (cssNew root order).created.cursor.view

/-- After successful map lookup, with sizes in bytes and representable products.
Kind uses the Linux UAPI map type number. -/
def mapAccessRc (t : Target) (kind : UInt32) (key value cpus readOnly readWrite : Nat) : Int :=
  match t with
  | .bpfMapElem =>
    let perCpu := [5, 6, 10].contains kind
    let capacity := if perCpu then ((value + 7) / 8) * 8 * cpus else value
    if !(perCpu || [1, 2, 9].contains kind) then -22
    else if readOnly > key ∨ readWrite > capacity then -13 else 0
  | .sockmap =>
    if kind ≠ 15 ∧ kind ≠ 18 then -22 else if readOnly > key then -13 else 0
  | .bpfSkStorageMap =>
    if kind ≠ 24 then -22 else if readWrite > value then -13 else 0
  | _ => -22

def Target.socketSkip : Target → Bool
  | .tcp | .udp | .unix => true
  | _ => false

/-- Token targets subtract one from callback metadata, even on an empty traversal. -/
def Target.start (t : Target) (id : UInt64) (xs : List α) : Session α :=
  if xs.isEmpty && (t.socketSkip || t == .netlink) then ⟨id, 0 - 1, [], false⟩
  else Session.start id xs

/-- One callback opportunity. 'none' means in_stop, including ksym's private
iterator context. live encodes the target's dead/unhashed-object check. -/
def Target.tick (t : Target) (live : α → Bool) (p : Program α σ)
    (q : Session α) (s : σ) : Tick α σ :=
  if q.finished then ⟨q, 0, [], s⟩
  else match q.pending with
    | [] =>
      if t = .dmabuf then ⟨{ q with finished := true }, 0, [], s⟩
      else Loops.tick p q s
    | x :: xs =>
      if t.socketSkip && !live x then
        let seq := if xs.isEmpty then q.seqNum - 1 else q.seqNum
        ⟨{ q with pending := xs, seqNum := seq }, 0, [], s⟩
      else if t = .cgroup then
        let (d, bytes, state) := if live x then p q.id q.seqNum (some x) s else (.accept, [], s)
        let rest := if d = .retry then [] else xs
        let seq := if rest.isEmpty then q.seqNum else q.seqNum + 1
        ⟨{ q with pending := rest, seqNum := seq }, 0, bytes, state⟩
      else Loops.tick p q s

/-- A show or terminal overflow with no preceding bytes gives E2BIG.
room is positive. Filling the buffer exactly sets seq_has_overflowed. -/
def Target.boundedTick (t : Target) (live : α → Bool) (p : Program α σ)
    (room : Nat) (q : Session α) (s : σ) : Tick α σ :=
  let r := t.tick live p q s
  if r.rc = 0 ∧ room ≤ r.output.length then ⟨q, -7, [], r.state⟩ else r

/-- Restart at a read boundary with positive file index and unvisited objects.
Other targets assume start recovered the supplied position. -/
def Target.resume (t : Target) (q : Session α) : Except Int (Session α) :=
  match t with
  | .cgroup => .error (-95)
  | .dmabuf => .ok { q with pending := [] }
  | _ => .ok q

/-- Logical attempts in one traversal, assuming sufficient output space. -/
def Target.attempts (t : Target) (live : α → Bool) (p : Program α σ) :
    Nat → Session α → σ → Session α × σ
  | 0, q, s => (q, s)
  | n + 1, q, s =>
    let r := t.tick live p q s
    t.attempts live p n r.session r.state

end Silmaril.Machine.BPF.Iterators
