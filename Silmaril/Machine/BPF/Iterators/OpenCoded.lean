module

public import Silmaril.Machine.BPF.Loops.Defs

/-! Linux v6.18 iterator snapshots. Objects are values or caller-resolved handles.
See [profiles and sources](../../../../docs/projects/bpf/Iterators.md). -/

@[expose] public section

namespace Silmaril.Machine.BPF.Iterators

open Loops
variable {α : Type}

inductive Family where
  | num | bits | task | taskVma | css | cssTask | scxDsq | kmemCache | dmabuf
  | testmodSeq
  deriving DecidableEq, Repr

/-- Selected build switches. Registration, BTF and a compatible program are assumed. -/
structure Config where
  bpfSyscall : Bool := true
  bpfEvents : Bool := true
  cgroups : Bool := false
  schedClassExt : Bool := false
  dmaSharedBuffer : Bool := false
  testmod : Bool := false

def Family.enabled (f : Family) (c : Config) : Bool :=
  c.bpfSyscall && match f with
    | .css | .cssTask => c.cgroups
    | .scxDsq => c.schedClassExt
    | .dmabuf => c.dmaSharedBuffer
    | .testmodSeq => c.testmod
    | _ => true

inductive Site where
  | lsm | traceIter | tracing | tracepoint | perfEvent | structOps | syscall | other
  deriving DecidableEq, Repr

/-- Facts about the enclosing scope. RCU protection must survive across calls.
Argument validity, including trusted or RCU-qualified pointers, is assumed. -/
structure Context where
  site : Site
  rcu : Bool
  sleepable : Bool
  maySleep : Bool

def Family.contextOK (f : Family) (c : Context) : Bool :=
  match f with
  | .task | .css => c.rcu
  | .scxDsq => c.rcu && c.site != .other
  | .cssTask => c.site == .lsm || c.site == .traceIter || c.sleepable
  | .kmemCache | .dmabuf => c.sleepable && !c.rcu && c.maySleep
  | _ => true

/-- In these implementations a NULL position is also the starting position. -/
def Family.restarts : Family → Bool
  | .css | .scxDsq | .dmabuf => true
  | _ => false

/-- Obligations retained even after NULL. VMA includes storage, a task reference
and the mmap read lock. Deferred unlock means queueing IRQ work on destroy. -/
inductive Lease where
  | none | bitStorage | cssTaskState | vma (deferred : Bool)
  deriving DecidableEq, Repr

/-- Between calls the iterator owns a reference or has a cursor linked at this item. -/
inductive Hold where
  | taskRef | dmaRef | cacheRef | dsqCursor
  deriving DecidableEq, Repr

structure Snapshot (α : Type) where
  family : Family
  created : Created α
  lease : Lease := .none
  hold : α → Option Hold := fun _ => none

def Snapshot.error (f : Family) (rc : Int) : Snapshot α :=
  { family := f, created := .empty rc }

structure Position (α : Type) where
  rest : Cursor α
  current : Option α

def Snapshot.start (it : Snapshot α) : Position α := ⟨it.created.cursor, none⟩

/-- Outer none rejects a call outside the chosen profile or a live slot.
Constructor errno is separate and still requires destroy. -/
def Snapshot.init (it : Snapshot α) (cfg : Config) (ctx : Context)
    (slot : Slot (Position α)) : Option (Int × Slot (Position α)) :=
  if it.family.enabled cfg && it.family.contextOK ctx then
    (slot.new it.start).map (fun s => (it.created.rc, s))
  else none

def Snapshot.held (it : Snapshot α) (q : Position α) : Option (Hold × α) :=
  q.current.bind fun x => (it.hold x).map fun h => (h, x)

/-- Direct next on an initialized slot. Replaces the previous hold.
At NULL no item is held, but the scope lease is unchanged. -/
def Snapshot.next (it : Snapshot α) (q : Position α) : Option α × Position α :=
  match q.rest.pull with
  | some (x, rest) => (some x, ⟨rest, some x⟩)
  | none => (none, if it.family.restarts then it.start else ⟨.items [], none⟩)

/-- Observe until first NULL, as in bpf_for_each. -/
def Snapshot.pull (it : Snapshot α) : Next (Position α) α := fun q =>
  let (x, rest) := it.next q
  x.map fun v => (v, rest)

/-- A caller-supplied change to the unvisited suffix between yields.
This abstracts interference without assuming a consistent snapshot. -/
def Snapshot.changing (it : Snapshot α) (update : α → Cursor α → Cursor α) :
    Next (Position α) α := fun q =>
  (it.pull q).map fun (x, pos) => (x, { pos with rest := update x pos.rest })

/-- Cleanup due on destruction, including break before NULL. -/
def Snapshot.destroy (it : Snapshot α) (slot : Slot (Position α)) :
    Option ((Lease × Option (Hold × α)) × Slot (Position α)) :=
  match slot with
  | .free => none
  | .active q => some ((it.lease, it.held q), .free)
  | .drained => some ((it.lease, none), .free)

/-! ## Constructors -/

def numNew (lo hi : Int32) : Snapshot Int :=
  { family := .num, created := Loops.numNew lo hi }

def taskNew (init : TaskChain α) (others : List (TaskChain α))
    (target : Option (TaskChain α)) (flags : UInt32) : Snapshot α :=
  { family := .task, created := Loops.taskNew init others target flags }

/-- Normalized u64 words. copyRc is the nonpositive probe-read result. -/
def bitsNew (words : Array UInt64) (present sizeOK allocated : Bool)
    (copyRc : Int) : Snapshot Nat :=
  let heap := words.size > 1
  if !present || words.size == 0 then .error .bits (-22)
  else if words.size > 511 then .error .bits (-7)
  else if heap ∧ !sizeOK then .error .bits (-7)
  else if heap ∧ !allocated then .error .bits (-12)
  else if copyRc ≠ 0 then .error .bits (if heap then copyRc else -14)
  else { family := .bits, created := Loops.bitsNew words
         lease := if heap then .bitStorage else .none }

/-- Non-per-CPU allocator limit and the CONFIG_BPF_EVENTS probe-read fallback. -/
def bitsConfigured (cfg : Config) (nodeBytes : Nat) (words : Array UInt64)
    (present allocated : Bool) (copyRc : Int) : Snapshot Nat :=
  bitsNew words present (8 * words.size + nodeBytes ≤ 4096) allocated
    (if cfg.bpfEvents then copyRc else -14)

structure Vma where
  start : UInt64
  limit : UInt64
  deriving DecidableEq, Repr

structure Mmap where
  allocated : Bool := true
  hasMm : Bool := true
  irqsDisabled : Bool := false
  preemptRT : Bool := false
  workBusy : Bool := false
  tryLock : Bool := true

def Mmap.busy (m : Mmap) : Bool :=
  (m.irqsDisabled && (m.preemptRT || m.workBusy)) || !m.tryLock

def vmasFrom (vmas : List Vma) (addr : UInt64) : List Vma :=
  vmas.filter fun v => addr < v.limit

/-- Ordered, nonoverlapping, nonempty half-open VMAs on a 64-bit host. -/
def taskVmaNew (m : Mmap) (vmas : List Vma) (addr : UInt64) : Snapshot Vma :=
  if !m.allocated then .error .taskVma (-12)
  else if !m.hasMm then .error .taskVma (-2)
  else if m.busy then .error .taskVma (-16)
  else { family := .taskVma, lease := .vma m.irqsDisabled
         created := ⟨0, .items (vmasFrom vmas addr)⟩ }

/-- Helper 180 uses the same lock policy, without allocating an iterator.
The callback runs under the lock only on containment. Its return code is ignored. -/
def findVma {σ : Type} (taskPresent : Bool) (m : Mmap) (vmas : List Vma)
    (addr flags : UInt64) (callback : Vma → σ → σ) (s : σ) : Reply σ :=
  if flags ≠ 0 then ⟨-22, s⟩
  else if !taskPresent || !m.hasMm then ⟨-2, s⟩
  else if m.busy then ⟨-16, s⟩
  else match (vmasFrom vmas addr).head? with
    | none => ⟨-2, s⟩
    | some v => if v.start ≤ addr then ⟨0, callback v s⟩ else ⟨-2, s⟩

/-- Ordered children, represented by first child and remaining siblings. -/
inductive Forest (α : Type) where
  | nil
  | node (value : α) (children siblings : Forest α)

def Forest.pre : Forest α → List α
  | .nil => []
  | .node x children siblings => x :: (children.pre ++ siblings.pre)

def Forest.post : Forest α → List α
  | .nil => []
  | .node x children siblings => children.post ++ x :: siblings.post

structure Css (α : Type) where
  value : α
  children : Forest α
  parents : List α

/-- Orders 2, 3, 4 include start. SELF_ONLY is reserved for the seq target. -/
def cssNew (start : Css α) (flags : UInt32) : Snapshot α :=
  let tree := Forest.node start.value start.children .nil
  if flags = 2 then { family := .css, created := ⟨0, .items tree.pre⟩ }
  else if flags = 3 then { family := .css, created := ⟨0, .items tree.post⟩ }
  else if flags = 4 then { family := .css, created := ⟨0, .items (start.value :: start.parents)⟩ }
  else .error .css (-22)

structure Member (α : Type) where
  task : α
  leader : Bool
  liveThreads : Bool

structure CssSet (α : Type) where
  tasks : List (Member α)
  migrating : List (Member α)
  dying : List (Member α)

def CssSet.members (s : CssSet α) (procs : Bool) : List (Member α) :=
  let ordinary := s.tasks ++ s.migrating
  if procs then ordinary.filter (·.leader) ++ s.dying.filter (fun t => t.leader && t.liveThreads)
  else ordinary

structure Domain (α : Type) where
  main : CssSet α
  threaded : List (CssSet α)

def cssTaskNew (sets : List (Domain α)) (flags : UInt32) (allocated : Bool) : Snapshot α :=
  if flags ≠ 0 ∧ flags ≠ 1 ∧ flags ≠ 3 then .error .cssTask (-22)
  else if !allocated then .error .cssTask (-12)
  else
    let selected := sets.flatMap fun d => d.main :: (if flags = 3 then d.threaded else [])
    let tasks := (selected.flatMap fun s => s.members (flags != 0)).map Member.task
    { family := .cssTask, created := ⟨0, .items tasks⟩
      lease := .cssTaskState, hold := fun _ => some .taskRef }

structure Queued (α : Type) where
  task : α
  seq : UInt32
  deriving DecidableEq, Repr

structure Dsq (α : Type) where
  cutoff : UInt32
  entries : List (Queued α)

/-- Negation of u32_before(cutoff, enqueue sequence), including wraparound. -/
def visible (cutoff seq : UInt32) : Bool := (cutoff - seq).toNat < 2^31

def Dsq.eligible (q : Dsq α) (rev : Bool) : List (Queued α) :=
  (if rev then q.entries.reverse else q.entries).filter fun e => visible q.cutoff e.seq

def scxDsqNew (running : Bool) (findUser : UInt64 → Option (Dsq α))
    (id flags : UInt64) : Snapshot α :=
  if !running then .error .scxDsq (-19)
  else if flags ≠ 0 ∧ flags ≠ 65536 then .error .scxDsq (-22)
  else match findUser id with
    | none => .error .scxDsq (-2)
    | some q =>
      { family := .scxDsq, created := ⟨0, .items ((q.eligible (flags != 0)).map Queued.task)⟩
        hold := fun _ => some .dsqCursor }

structure Cache (α : Type) where
  object : α
  refs : Int
  deriving DecidableEq, Repr

def cacheGet (refs : Int) : Int := if refs > 0 then refs + 1 else refs

/-- At release time, 1 requests kmem_cache_destroy outside slab_mutex. -/
def cachePut (refs : Int) : Option Int :=
  if refs > 1 then some (refs - 1) else if refs = 1 then none else some refs

def kmemCacheNew (caches : List (Cache α)) : Snapshot (Cache α) :=
  { family := .kmemCache, created := ⟨0, .items caches⟩
    hold := fun c => if c.refs > 0 then some .cacheRef else none }

/-- Global list order, with the outcome of file_ref_get for each candidate. -/
def dmabufNew (buffers : List α) (canGet : α → Bool) : Snapshot α :=
  { family := .dmabuf, created := ⟨0, .items (buffers.filter canGet)⟩
    hold := fun _ => some .dmaRef }

/-- Selftest module only. -/
def testmodSeqNew (value : Int64) (count : Int32) : Snapshot Int64 :=
  if count.toInt < 0 then .error .testmodSeq (-22)
  else { family := .testmodSeq, created := ⟨0, .span (fun _ => value) 0 count.toInt.toNat⟩ }

end Silmaril.Machine.BPF.Iterators
