module

public import Silmaril.Machine.Lemon.Native.Defs
public import Silmaril.Formats.Lemon.Runtime.Memory.Defs

/-! SysV compilation of a no-error-recovery Lemon machine and action handler. -/
@[expose] public section
namespace Silmaril.Machine.Lemon.Compilation

open Silmaril.X86 (Word)
open Silmaril.X86.Sse9 (XState)
open Silmaril.Formats.Lemon.Runtime
open Silmaril.Formats.Lemon.Runtime.Memory (Storage Layout Encoding)
open Native
open Silmaril.Machine.SystemV.Abi

namespace Bytes
/-- Physical bytes are distinct from logical ownership. Released blocks can still
have mapped, writable bytes in the allocator's arena. -/
def view (s : XState) : Memory.Memory Unit where
  bytes a := (s.m.memory.bytes.get? a).map (fun b => UInt8.ofNat b.toNat)
  owner := fun _ => none
  activeObject := fun _ => none
end Bytes

structure Span where
  base : Nat
  size : Nat

def Span.has (r : Span) (a : Nat) : Prop := r.base ≤ a ∧ a < r.base + r.size

def Span.disjoint (r q : Span) : Prop := r.base + r.size ≤ q.base ∨ q.base + q.size ≤ r.base

def Span.writable (r : Span) (s : XState) : Prop :=
  0 < r.base ∧ r.base + r.size ≤ userLimit ∧
  s.m.memory.Permitted .read r.base r.size ∧ s.m.memory.Permitted .write r.base r.size ∧
  (Bytes.view s).present r.base r.size

def Span.preserved (r : Span) (before after : XState) : Prop :=
  ∀ a, r.has a → after.m.memory.bytes.get? a = before.m.memory.bytes.get? a

inductive StackStorage (Domain : Type) where
  | inline
  | external (base : Word) (capacity : Nat) (domain : Domain)

def StackStorage.capacity {D : Type} (layout : Layout) : StackStorage D → Nat
  | .inline => layout.capacity
  | .external _ cap _ => cap

def StackStorage.block {D : Type} (layout : Layout) : StackStorage D → Option Span
  | .inline => none
  | .external address cap _ => some ⟨address.toNat, cap * layout.entrySize⟩

def StackStorage.start {D : Type} (layout : Layout) (base : Word) : StackStorage D → Nat
  | .inline => base.toNat + layout.inlineOffset
  | .external address _ _ => address.toNat

structure Live (C A K S V D : Type) where
  parser : Parser C A K S V
  stackStorage : StackStorage D

structure Object (C A K S V D : Type) where
  storage : Storage D
  live : Option (Live C A K S V D)

def Object.spans {C A K S V D : Type} (layout : Layout) (base : Word)
    (object : Object C A K S V D) : List Span :=
  ⟨base.toNat, object.storage.size layout⟩ ::
    (object.live.bind (·.stackStorage.block layout)).toList

structure State (C A K S V D W : Type) where
  objects : Word → Option (Object C A K S V D)
  world : W

def State.set {C A K S V D W : Type} (state : State C A K S V D W)
    (base : Word) (object : Option (Object C A K S V D)) (world : W) : State C A K S V D W :=
  ⟨fun a => if a = base then object else state.objects a, world⟩

inductive Method where
  | init | alloc | push | finalize | free | fallback
  deriving DecidableEq

/-- Optional exports are absent in configurations such as ENGINEALWAYSONSTACK. -/
structure Entries where
  init : Word
  heap : Option (Word × Word)
  push : Word
  finalize : Word
  fallback : Option Word

def Entries.address (e : Entries) : Method → Option Word
  | .init => some e.init
  | .alloc => e.heap.map Prod.fst
  | .push => some e.push
  | .finalize => some e.finalize
  | .free => e.heap.map Prod.snd
  | .fallback => e.fallback

inductive Request (C A S T D : Type) where
  | init (base : Word) (context : C)
  | alloc (callback : Word) (domain : D) (context : C)
  | push (base : Word) (input : Input S T) (extra : A)
  | finalize (base : Word)
  | free (callback base : Word)
  | fallback (major : BitVec 32)

def Request.method {C A S T D : Type} : Request C A S T D → Method
  | .init .. => .init
  | .alloc .. => .alloc
  | .push .. => .push
  | .finalize .. => .finalize
  | .free .. => .free
  | .fallback .. => .fallback

def Request.object {C A S T D : Type} : Request C A S T D → Option Word
  | .init base _ | .push base .. | .finalize base | .free _ base => some base
  | .alloc .. | .fallback .. => none

inductive Hook where
  | outerAlloc | outerFree | limit | resize | stackFree
  deriving DecidableEq

structure StackEntries where
  limit : Word
  resize : Word
  free : Word

variable {C A K S R T V W O D : Type}

/-- Domain membership for the caller's indirect pointers is distinct from the
context-dependent allocator used for the generated stack hooks. Allocator
relations describe semantic state such as OOM flags and bookkeeping. -/
structure Outer (D W : Type) where
  allocates : Word → D → Prop
  releases : Word → D → Prop
  allocate : D → Nat → W → Option Word → W → Prop
  release : D → Word → W → W → Prop

structure Growth (C D W : Type) where
  entries : StackEntries
  domain : C → D
  maxCapacity : Nat
  limit : C → W → BitVec 32
  resize : C → D → Option Span → Nat → W → Option Word → W → Prop
  release : C → D → Span → W → W → Prop

/-- The action world includes input/context lifetimes and semantic ownership. Its
write rights are given before the call. The parser storage and allocator arena
are accounted for separately. -/
structure Representation (C A K S T V D W : Type) where
  encoding : Encoding C A K S V W
  context : C → Word
  extra : A → Word
  major : Input S T → BitVec 32
  token : T → List Arg
  inputAt : Input S T → W → XState → Prop
  contextReady : C → W → Prop
  worldAt : State C A K S V D W → XState → Prop
  worldWrites : Request C A S T D → State C A K S V D W → Nat → Prop

structure Spec (C A K S R T V W O D : Type) where
  layout : Layout
  entries : Entries
  machine : Machine K S R T V
  handler : Handler C A K S R T V W O
  rep : Representation C A K S T V D W
  outer : Outer D W
  growth : Option (Growth C D W)
  fallback : BitVec 32 → Option (BitVec 32)
  effectsAt : Request C A S T D → XState → XState → List (Event S R O) → Prop

def Spec.WellFormed (spec : Spec C A K S R T V W O D) : Prop :=
  spec.layout.WellFormed ∧ spec.layout.pointerBits = 64 ∧ spec.layout.allocSizeBits = 64 ∧
  spec.layout.convention = "sysv64" ∧ spec.layout.heapAPI = spec.entries.heap.isSome ∧
  (∀ field ∈ spec.layout.context, field.width = 8) ∧
  (∀ field ∈ spec.layout.extra, field.width = 8) ∧
  (∀ g ∈ spec.growth, spec.layout.capacity ≤ g.maxCapacity ∧ 2 * g.maxCapacity + 100 < 2 ^ 31) ∧
  (∀ base, spec.rep.encoding.pointer base = Ffi.bytesOfNat base 0 8) ∧
  (∀ context, spec.rep.encoding.context context = (Arg.word (spec.rep.context context)).bytes) ∧
  (∀ extra, spec.rep.encoding.extra extra = (Arg.word (spec.rep.extra extra)).bytes)

def Spec.contextArgs (spec : Spec C A K S R T V W O D) (context : C) : List Arg :=
  spec.layout.context.toList.map fun _ => .word (spec.rep.context context)

def Spec.args (spec : Spec C A K S R T V W O D) : Request C A S T D → List Arg
  | .init base context => .word base :: spec.contextArgs context
  | .alloc callback _ context => .word callback :: spec.contextArgs context
  | .push base input extra =>
    let token := match input with | .eof t | .token _ t => t
    [.word base, .int (spec.rep.major input)] ++ spec.rep.token token ++
      spec.layout.extra.toList.map (fun _ => .word (spec.rep.extra extra))
  | .finalize base => [.word base]
  | .free callback base => [.word base, .word callback]
  | .fallback major => [.int major]

def Spec.watch (spec : Spec C A K S R T V W O D) (req : Request C A S T D) (pc : Word) :
    Option (Hook × Transfer) :=
  let outer := match req with
    | .alloc callback .. => if pc = callback then some (Hook.outerAlloc, Transfer.indirect) else none
    | .free callback base => if base ≠ 0 ∧ pc = callback then
        some (Hook.outerFree, Transfer.indirect) else none
    | _ => none
  outer.orElse fun _ => spec.growth.bind fun g =>
    if pc = g.entries.limit then some (.limit, .direct)
    else if pc = g.entries.resize then some (.resize, .direct)
    else if pc = g.entries.free then some (.stackFree, .direct)
    else none

def Spec.liveAt (spec : Spec C A K S R T V W O D) (base : Word)
    (live : Live C A K S V D) (world : W) (s : XState) : Prop :=
  let l := spec.layout
  let e := spec.rep.encoding
  let mem := Bytes.view s
  let p := live.parser
  let start := live.stackStorage.start l base
  let cap := live.stackStorage.capacity l
  let slot := fun i => start + i * l.entrySize
  p.stack.length < cap ∧ start % l.entryAlign = 0 ∧
  (match live.stackStorage with
  | .inline => True
  | .external _ _ domain => ∃ growth ∈ spec.growth,
    l.capacity < cap ∧ cap ≤ growth.maxCapacity ∧ domain = growth.domain p.context) ∧
  mem.reads base.toNat l.topPtr (e.pointer (slot p.stack.length)) ∧
  mem.reads base.toNat l.basePtr (e.pointer start) ∧
  mem.reads base.toNat l.endPtr (e.pointer (slot (cap - 1))) ∧
  mem.reads start l.control (e.control spec.machine.initial) ∧
  mem.reads start l.major e.sentinelMajor ∧
  mem.readsOptional base.toNat l.context (e.context p.context) ∧
  (∀ extra ∈ p.lastExtra, mem.readsOptional base.toNat l.extra (e.extra extra)) ∧
  (∀ i entry, p.stack[i]? = some entry → Memory.EntryAt l e mem (slot (p.stack.length - i)) entry) ∧
  e.ownsValues p.stack world

def Spec.represents (spec : Spec C A K S R T V W O D) (state : State C A K S V D W)
    (s : XState) : Prop :=
  spec.rep.worldAt state s ∧
  ∀ base object, state.objects base = some object →
    base.toNat % spec.layout.objectAlign = 0 ∧
    spec.layout.objectSize ≤ object.storage.size spec.layout ∧
    (object.spans spec.layout base).Pairwise Span.disjoint ∧
    (∀ r ∈ object.spans spec.layout base, r.writable s ∧
      ∀ other obj, other ≠ base → state.objects other = some obj →
        ∀ q ∈ obj.spans spec.layout other, r.disjoint q) ∧
    ∀ live ∈ object.live, spec.liveAt base live state.world s

/-- The arena is the free part of an allocator's mapped storage at entry.
The caller can also protect arbitrary bytes, including other borrowed resources. -/
structure Frame where
  image : Silmaril.Machine.Link.Contract.Image
  stackLow : Nat
  arena : Nat → Prop
  reserved : Nat → Prop

def Request.canAllocate {C A S T D : Type} : Request C A S T D → Prop
  | .alloc .. | .push .. => True
  | _ => False

def Request.canAffectWorld {C A S T D : Type} : Request C A S T D → Prop
  | .init .. | .fallback .. => False
  | _ => True

def Spec.bounds (spec : Spec C A K S R T V W O D) (req : Request C A S T D)
    (state : State C A K S V D W) (frame : Frame) (s : XState) : Bounds where
  code := frame.image
  stackLow := frame.stackLow
  stackHigh := sp s
  writes a := (req.canAllocate ∧ frame.arena a) ∨
    (req.canAffectWorld ∧ spec.rep.worldWrites req state a) ∨
    ∃ base object, req.object = some base ∧ state.objects base = some object ∧
      ((⟨base.toNat, spec.layout.objectSize⟩ : Span).has a ∨
        ∃ live ∈ object.live, ∃ r ∈ live.stackStorage.block spec.layout, r.has a)

def Spec.frameAt (spec : Spec C A K S R T V W O D) (req : Request C A S T D)
    (state : State C A K S V D W) (frame : Frame) (s : XState) : Prop :=
  let b := spec.bounds req state frame s
  UserMemory s.m.memory ∧ Loaded frame.image s.m.memory ∧
  (match req with
  | .alloc callback .. => executable frame.image callback.toNat
  | .free callback base => base ≠ 0 → executable frame.image callback.toNat
  | _ => True) ∧
  0 < b.stackLow ∧ b.stackLow + 128 ≤ sp s ∧
  s.m.memory.Permitted .write b.stackLow (sp s - b.stackLow) ∧
  (∀ a, b.scratch a → ¬ frame.arena a ∧ ¬ spec.rep.worldWrites req state a) ∧
  (∀ a, frame.reserved a → ¬ b.scratch a ∧ ¬ b.writes a) ∧
  (∀ a, sp s ≤ a → a < sp s + 8 → ¬ b.writes a) ∧
  ∀ base object, state.objects base = some object →
    ∀ r ∈ object.spans spec.layout base, ∀ a, r.has a →
      ¬ b.scratch a ∧ ¬ frame.arena a ∧ ¬ spec.rep.worldWrites req state a ∧
      (req.object ≠ some base → ¬ b.writes a)

def Spec.ready (spec : Spec C A K S R T V W O D) (req : Request C A S T D)
    (state : State C A K S V D W) (s : XState) : Prop :=
  match req with
  | .init base context => (∃ storage, state.objects base = some ⟨storage, none⟩) ∧
      spec.rep.contextReady context state.world
  | .alloc callback domain context =>
    0 < callback.toNat ∧ callback.toNat < userLimit ∧ spec.outer.allocates callback domain ∧
      spec.rep.contextReady context state.world
  | .push base input _ => ∃ storage live, state.objects base = some ⟨storage, some live⟩ ∧
      spec.rep.contextReady live.parser.context state.world ∧ spec.rep.inputAt input state.world s
  | .finalize base => ∃ storage live, state.objects base = some ⟨storage, some live⟩ ∧
      spec.rep.contextReady live.parser.context state.world
  | .free callback base =>
    if base = 0 then spec.layout.nullFree = true
    else ∃ domain live, state.objects base = some ⟨.heap domain, some live⟩ ∧
      0 < callback.toNat ∧ callback.toNat < userLimit ∧ spec.outer.releases callback domain ∧
      spec.rep.contextReady live.parser.context state.world
  | .fallback major => (spec.fallback major).isSome

abbrev Calls := List (Invocation Hook)

def resultWord (p : Option Word) : Arg := .word (p.getD 0)

def Growth.atLimit (growth : Growth C D W) (context : C) (used : Nat) (world : W) : Prop :=
  (growth.limit context world).toInt ≤ (used : Int)

def Growth.queried (growth : Growth C D W) (frame : Frame) (contextPtr : Word)
    (context : C) (world : W)
    (query : Invocation Hook) : Prop :=
  query.hook = .limit ∧ query.agrees [.word contextPtr] (some (.int (growth.limit context world))) ∧
  query.entry.m.memory.WritesWithin query.final.m.memory
    (fun a => frame.stackLow ≤ a ∧ a < sp query.entry)

def Growth.newCapacity (growth : Growth C D W) (context : C) (used : Nat) (world : W) : Nat :=
  min (2 * used + 100) (growth.limit context world).toInt.toNat

def Frame.resizeResult (frame : Frame) (layout : Layout) (old : Option Span) (newSize : Nat)
    (resize : Invocation Hook) (address : Option Word) : Prop :=
  match address with
  | none => ∀ r ∈ old, r.preserved resize.entry resize.final
  | some base =>
    let fresh : Span := ⟨base.toNat, newSize⟩
    base.toNat % layout.entryAlign = 0 ∧ fresh.writable resize.final ∧
    (∀ a, fresh.has a → frame.arena a ∨ ∃ r ∈ old, base.toNat = r.base ∧ r.has a) ∧
    ∀ r ∈ old, ∀ i < r.size, resize.final.m.memory.bytes.get? (base.toNat + i) =
      resize.entry.m.memory.bytes.get? (r.base + i)

def Growth.resized (growth : Growth C D W) (contextPtr : Word) (context : C) (old : Option Span)
    (size : Nat) (world : W) (address : Option Word) (world' : W) (call : Invocation Hook) : Prop :=
  growth.resize context (growth.domain context) old size world address world' ∧
  call.hook = .resize ∧ call.agrees
    [.word (BitVec.ofNat 64 ((old.map Span.base).getD 0)), .word (BitVec.ofNat 64 size),
      .word contextPtr] (some (resultWord address))

/-- Actual stack allocator calls carry the parser's bound context. On a resize
failure, the old allocation remains owned. Successful realloc preserves the
old bytes in the replacement span and consumes the old allocation. -/
inductive Reserve (spec : Spec C A K S R T V W O D) (frame : Frame) (context : C)
    (used : Nat) : StackStorage D → W → Bool → StackStorage D → W → Calls → Prop where
  | room {stack world}
      (fits : used < stack.capacity spec.layout) :
      Reserve spec frame context used stack world true stack world []
  | fixedFull {stack world}
      (full : used = stack.capacity spec.layout) (fixed : spec.growth = none) :
      Reserve spec frame context used stack world false stack world []
  | atLimit {stack world query growth}
      (configured : spec.growth = some growth) (full : used = stack.capacity spec.layout)
      (defined : 2 * used + 100 < 2 ^ 31)
      (limit : growth.atLimit context used world)
      (observed : growth.queried frame (spec.rep.context context) context world query) :
      Reserve spec frame context used stack world false stack world [query]
  | resize {stack world query growth resize address world' capacity}
      (configured : spec.growth = some growth) (full : used = stack.capacity spec.layout)
      (defined : 2 * used + 100 < 2 ^ 31)
      (size : capacity = growth.newCapacity context used world)
      (larger : used < capacity) (bounded : capacity ≤ growth.maxCapacity)
      (noWrap : capacity * spec.layout.entrySize < userLimit)
      (observed : growth.queried frame (spec.rep.context context) context world query)
      (resized : growth.resized (spec.rep.context context) context (stack.block spec.layout)
        (capacity * spec.layout.entrySize) world address world' resize)
      (memory : frame.resizeResult spec.layout (stack.block spec.layout)
        (capacity * spec.layout.entrySize) resize address) :
      Reserve spec frame context used stack world address.isSome
        ((address.map fun base => .external base capacity (growth.domain context)).getD stack)
        world' [query, resize]

/-- Only a shift or an empty reduction can ask for more stack. Failure runs
the existing Lemon cleanup and overflow handler on the old live entries. -/
inductive Feed (spec : Spec C A K S R T V W O D) (frame : Frame) (context : C) (extra : A)
    (input : Input S T) : List (Entry K S V) → StackStorage D → W →
      List (Entry K S V) → StackStorage D → W → List (Event S R O) → Calls → Prop where
  | shift {stack block block' world world' major minor target calls}
      (token : input = .token major minor)
      (action : spec.machine.decide (spec.machine.top stack) input = .shift target)
      (room : Reserve spec frame context (stack.length + 1) block world true block' world' calls) :
      Feed spec frame context extra input stack block world
        (⟨target, major, spec.machine.shiftValue minor⟩ :: stack) block' world' [.shift major] calls
  | reduce {stack block checked final world reserved middle after rule arity value out effects
      events growthCalls remaining}
      (action : spec.machine.decide (spec.machine.top stack) input = .reduce rule arity)
      (enough : arity ≤ stack.length)
      (room : Reserve spec frame context ((stack.drop arity).length + 1) block world
        true checked reserved growthCalls)
      (apply : spec.handler.reduce context extra rule (stack.take arity) input reserved value middle effects)
      (rest : Feed spec frame context extra input
        (⟨spec.machine.goto rule (spec.machine.top (stack.drop arity)), spec.machine.lhs rule, value⟩ ::
          stack.drop arity) checked middle out final after events remaining) :
      Feed spec frame context extra input stack block world out final after
        (.reduce rule :: effects.map Event.effect ++ events) (growthCalls ++ remaining)
  | accept {root block before after effects}
      (action : spec.machine.decide root.control input = .accept)
      (apply : spec.handler.accept context extra before after effects) :
      Feed spec frame context extra input [root] block before [] block after
        (.accept :: effects.map Event.effect) []
  | error {stack block before middle after report discard}
      (action : spec.machine.decide (spec.machine.top stack) input = .error)
      (onError : spec.handler.syntaxError context extra input before middle report)
      (onDiscard : spec.handler.discardInput context extra input middle after discard) :
      Feed spec frame context extra input stack block before stack block after
        ([.syntaxError] ++ report.map Event.effect ++ [.discardInput] ++ discard.map Event.effect) []
  | overflow {stack block before failed middle after events effects calls}
      (action : (∃ major minor target, input = .token major minor ∧
          spec.machine.decide (spec.machine.top stack) input = .shift target) ∨
        (∃ rule, spec.machine.decide (spec.machine.top stack) input = .reduce rule 0))
      (full : Reserve spec frame context (stack.length + 1) block before false block failed calls)
      (cleanup : Cleanup spec.handler context (some extra) stack failed middle events)
      (onOverflow : spec.handler.overflow context extra middle after effects) :
      Feed spec frame context extra input stack block before [] block after
        (events ++ [.overflow] ++ effects.map Event.effect) calls

def Spec.releaseStack (spec : Spec C A K S R T V W O D) (context : C)
    (stack : StackStorage D) (before after : W) (calls : Calls) : Prop :=
  match stack with
  | .inline => after = before ∧ calls = []
  | .external base capacity domain => ∃ growth release,
    spec.growth = some growth ∧ domain = growth.domain context ∧
    growth.release context domain ⟨base.toNat, capacity * spec.layout.entrySize⟩ before after ∧
    calls = [release] ∧ release.hook = .stackFree ∧
    release.agrees [.word base, .word (spec.rep.context context)] none

def Spec.dispose (spec : Spec C A K S R T V W O D) (live : Live C A K S V D)
    (before after : W) (events : List (Event S R O)) (calls : Calls) : Prop :=
  ∃ cleaned, Cleanup spec.handler live.parser.context live.parser.lastExtra live.parser.stack
    before cleaned events ∧ spec.rep.encoding.ownsValues [] cleaned ∧
    spec.releaseStack live.parser.context live.stackStorage cleaned after calls

/-- The abstract lifecycle selects the allowed register result, callback trace,
event trace and post-state. Action events are semantic events interpreted by the
supplied handler. Callback observations are extracted from the native run. -/
inductive Outcome (spec : Spec C A K S R T V W O D) (frame : Frame)
    (before : State C A K S V D W) :
    Request C A S T D → Option Arg → Calls → List (Event S R O) → State C A K S V D W → Prop where
  | init {base storage context}
      (raw : before.objects base = some ⟨storage, none⟩) :
      Outcome spec frame before (.init base context) none [] []
        (before.set base (some ⟨storage, some ⟨.init context, .inline⟩⟩) before.world)
  | allocNull {callback domain context call world}
      (alloc : spec.outer.allocate domain spec.layout.objectSize before.world none world)
      (observed : call.hook = .outerAlloc ∧
        call.agrees [.word (BitVec.ofNat 64 spec.layout.objectSize)] (some (.word 0))) :
      Outcome spec frame before (.alloc callback domain context) (some (.word 0)) [call] []
        { before with world }
  | alloc {callback domain context call base world}
      (fresh : before.objects base = none)
      (owned : ∀ a, (⟨base.toNat, spec.layout.objectSize⟩ : Span).has a → frame.arena a)
      (memory : (⟨base.toNat, spec.layout.objectSize⟩ : Span).writable call.final)
      (aligned : base.toNat % spec.layout.objectAlign = 0)
      (alloc : spec.outer.allocate domain spec.layout.objectSize before.world (some base) world)
      (observed : call.hook = .outerAlloc ∧
        call.agrees [.word (BitVec.ofNat 64 spec.layout.objectSize)] (some (.word base))) :
      Outcome spec frame before (.alloc callback domain context) (some (.word base)) [call] []
        (before.set base (some ⟨.heap domain, some ⟨.init context, .inline⟩⟩) world)
  | push {base storage live input extra stack block world events calls}
      (active : before.objects base = some ⟨storage, some live⟩)
      (feed : Feed spec frame live.parser.context extra input live.parser.stack live.stackStorage
        before.world stack block world events calls) :
      Outcome spec frame before (.push base input extra) none calls events
        (before.set base (some ⟨storage, some ⟨⟨live.parser.context, some extra, stack⟩, block⟩⟩) world)
  | finalize {base storage live world events calls}
      (active : before.objects base = some ⟨storage, some live⟩)
      (dispose : spec.dispose live before.world world events calls) :
      Outcome spec frame before (.finalize base) none calls events
        (before.set base (some ⟨storage, none⟩) world)
  | free {callback base domain live cleaned world events calls call}
      (active : before.objects base = some ⟨.heap domain, some live⟩)
      (dispose : spec.dispose live before.world cleaned events calls)
      (free : spec.outer.release domain base cleaned world)
      (observed : call.hook = .outerFree ∧ call.agrees [.word base] none) :
      Outcome spec frame before (.free callback base) none (calls ++ [call]) events
        (before.set base none world)
  | freeNull {callback}
      (enabled : spec.layout.nullFree = true) :
      Outcome spec frame before (.free callback 0) none [] [] before
  | fallback {major result}
      (query : spec.fallback major = some result) :
      Outcome spec frame before (.fallback major) (some (.int result)) [] [] before

/-- Full first-return correctness for each admitted invocation. The caller
supplies a related initial world and the actual linked callback providers.
An abstract derivation alone cannot witness this proposition. -/
def ValidCompilation (spec : Spec C A K S R T V W O D)
    (image : Silmaril.Machine.Link.Contract.Image) : Prop :=
  spec.WellFormed ∧ ImageWellFormed image ∧
  (∀ method address, spec.entries.address method = some address → executable image address.toNat) ∧
  (∀ growth ∈ spec.growth,
    let hooks := [growth.entries.limit, growth.entries.resize, growth.entries.free]
    hooks.Nodup ∧ ∀ address ∈ hooks, executable image address.toNat) ∧
  ∀ req state frame s exit address,
    frame.image = image → spec.entries.address req.method = some address → pc s = address →
    spec.watch req address = none → spec.watch req exit = none →
    callAt s exit (spec.args req) → spec.frameAt req state frame s →
    spec.represents state s → spec.ready req state s →
    Total (spec.bounds req state frame s) (spec.watch req) exit s fun calls final =>
      ∃ result events after, Outcome spec frame state req result calls events after ∧
        resultAt final result ∧ spec.represents after final ∧ spec.effectsAt req s final events

end Silmaril.Machine.Lemon.Compilation
