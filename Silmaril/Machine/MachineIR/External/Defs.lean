module

public import Silmaril.Machine.MachineIR.Defs
public import Silmaril.Machine.MachineIR.External.Protocol
public import Silmaril.X86.CallingConvention

/-! Completed-call observations for the pinned GNU/Linux AMD64 profile.
Symbol binding, external execution and the private callee footprint must
be justified by the caller. See `Lift` for the additional byte obligations. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.External
open Silmaril.X86 (Word sysv64)
open Silmaril.Process (Memory)
open Silmaril.Machine.RegisterFile (write)

inductive Symbol where
  | malloc | realloc | free
  | attrInit | attrType | attrDestroy
  | init | lock | trylock | unlock | destroy
  | create | join
  | memcpy | memmove | memset | memcmp | strlen
  deriving DecidableEq, Repr

def Symbol.linkName : Symbol → String
  | .attrInit => "pthread_mutexattr_init"
  | .attrType => "pthread_mutexattr_settype"
  | .attrDestroy => "pthread_mutexattr_destroy"
  | .init => "pthread_mutex_init"
  | .lock => "pthread_mutex_lock"
  | .trylock => "pthread_mutex_trylock"
  | .unlock => "pthread_mutex_unlock"
  | .destroy => "pthread_mutex_destroy"
  | .create => "pthread_create"
  | .join => "pthread_join"
  | .malloc => "malloc"
  | .free => "free"
  | .realloc => "realloc"
  | .memcpy => "memcpy"
  | .memmove => "memmove"
  | .memset => "memset"
  | .memcmp => "memcmp"
  | .strlen => "strlen"

/-- PLT entries at zero load bias in the pinned ELF. This identifies sites
only. It entails no assertion about runtime symbol resolution. -/
def plt : List (Word × Symbol) :=
  [(0xf620, .malloc), (0xf6f0, .realloc), (0xf080, .free),
   (0xfa00, .attrInit), (0xf260, .attrType), (0xfaa0, .attrDestroy),
   (0xfa70, .init), (0xfae0, .lock), (0xf3b0, .trylock), (0xf5c0, .unlock), (0xf250, .destroy),
   (0xf740, .create), (0xfa10, .join),
   (0xf4f0, .memcpy), (0xf790, .memmove), (0xf310, .memset), (0xf420, .memcmp), (0xf210, .strlen)]

/-- SysV AMD64 LP64 near return. Caller-saved registers, flags, XMM and
MXCSR status bits may change. The six nonvolatile GPRs, FS base and the
MXCSR control bits are preserved. -/
def returned (a b : State) : Bool :=
  let sp := a.cpu.core.read .rsp
  sp.toNat % sysv64.stackAlign == sysv64.entryResidue &&
    sp.toNat + sysv64.linkSize < 2^64 &&
    Silmaril.X86.Ext.loadN a.memory sp 8 == some b.cpu.core.rip &&
    b.cpu.core.read .rsp == sp + 8 &&
    sysv64.calleeSaved.all (fun r => a.cpu.core.read r == b.cpu.core.read r) &&
    a.cpu.core.fsBase == b.cpu.core.fsBase &&
    (a.cpu.mxcsr.bits >>> 6) == (b.cpu.mxcsr.bits >>> 6)

/-- A write through a non-null, writable pointer, observed in the reply. -/
def outWord (a b : State) (ptr : Word) : Option Word := do
  guard (ptr != 0 && a.memory.checkSpan .write ptr.toNat 8)
  Silmaril.X86.Ext.loadN b.memory ptr 8

/-- Inspect the arguments at function entry and the result at return.
This partial monitor recognizes only the documented *completed* operations.
Unmatched results and transitions have no lift. -/
def observe (sym : Symbol) (who : Name) (w : World) (a b : State) : Option (Event × World) := do
  let x := a.cpu.core.read .rdi
  let y := a.cpu.core.read .rsi
  let z := a.cpu.core.read .rdx
  let r := b.cpu.core.read .rax
  let rc := r.setWidth 32
  match sym with
  | .malloc => return w.grant (← malloc w.heap w.fresh x.toNat r)
  | .realloc => return w.grant (← realloc w.heap w.fresh x y.toNat r)
  | .free => return w.grant (← free w.heap x)
  | .attrInit | .attrType | .attrDestroy =>
    guard (x != 0 && rc == 0 && a.memory.checkSpan .write x.toNat 4)
    let kind := y.setWidth 32
    let new ← match sym with
      | .attrInit => if (w.attrs x).isNone then some (some false) else none
      | .attrType =>
        if (w.attrs x).isSome && (kind == 0 || kind == 1) then some (some (kind == 1)) else none
      | _ => if (w.attrs x).isSome then some none else none
    return (.attribute x, { w with attrs := write w.attrs x new })
  | .init =>
    guard (rc == 0 && a.memory.checkSpan .write x.toNat 40)
    let recursive ← if y == 0 then some false else w.attrs y
    w.newlock x recursive
  | .lock | .trylock | .unlock | .destroy =>
    guard (a.memory.checkSpan .write x.toNat 40)
    let m ← w.locks x
    if sym == .trylock && rc == 16 then
      guard ((m.take who).isNone)
      return (.busy m.name, w)
    guard (rc == 0)
    if sym == .destroy then
      guard m.holder.isNone
      return (.destroy m.name, { w with locks := write w.locks x none })
    let (event, next) ← if sym == .unlock then m.give who else m.take who
    return (event, { w with locks := write w.locks x (some next) })
  | .create =>
    guard (y == 0 && z != 0 && x != 0 && a.memory.checkSpan .write x.toNat 8)
    if rc != 0 then
      guard (rc == 11 || rc == 22 || rc == 1)
      return (.createFailure rc, w)
    w.fork (← outWord a b x) z (a.cpu.core.read .rcx)
  | .join =>
    guard (rc == 0)
    if y == 0 then w.join who x none
    else w.join who x (some (← outWord a b y))
  | .memcpy | .memmove =>
    let n := z.toNat
    guard (x != 0 && y != 0 && r == x && a.memory.checkSpan .write x.toNat n)
    if sym == .memcpy then
      guard (x.toNat + n ≤ y.toNat || y.toNat + n ≤ x.toNat)
    let src ← a.memory.readBytes y.toNat n
    guard (b.memory.readBytes x.toNat n == some src)
    return (.copy x y n, w)
  | .memset =>
    let n := z.toNat
    let byte := y.setWidth 8
    guard (x != 0 && r == x && a.memory.checkSpan .write x.toNat n)
    guard (b.memory.readBytes x.toNat n == some (List.replicate n byte))
    return (.fill x byte n, w)
  | .memcmp =>
    guard (x != 0 && y != 0)
    let xs ← a.memory.readBytes x.toNat z.toNat
    let ys ← a.memory.readBytes y.toNat z.toNat
    guard (compare (xs.map BitVec.toNat) (ys.map BitVec.toNat) == compare rc.toInt 0)
    return (.compare x y z.toNat, w)
  | .strlen =>
    guard (x != 0)
    let bytes ← a.memory.readBytes x.toNat (r.toNat + 1)
    guard (bytes.idxOf 0 == r.toNat)
    return (.length x r.toNat, w)

/-- The resolver names actual external entries or independently justified
PLT shortcuts. An unbound target does not produce an event. -/
def admit (resolve : Word → Option Symbol) (handle : Option Word) (w : World)
    (a b : State) : Option (Symbol × Name × Event × World) := do
  guard (returned a b)
  let sym ← resolve a.cpu.core.rip
  let who ← w.actor handle
  let (event, next) ← observe sym who w a b
  return (sym, who, event, next)

def inSpan (addr : Word) (n pos : Nat) : Prop :=
  addr ≠ 0 ∧ addr.toNat ≤ pos ∧ pos < addr.toNat + n

def allocationAt (w : World) (addr : Word) (pos : Nat) : Prop :=
  ∃ e, w.heap.at? addr = some e ∧ inSpan addr e.size pos

/-- Client memory allowed to change. A failed positive realloc must
preserve the existing client block. -/
def writes (sym : Symbol) (w v : World) (a b : State) (pos : Nat) : Prop :=
  let x := a.cpu.core.read .rdi
  let r := b.cpu.core.read .rax
  match sym with
  | .malloc => allocationAt v r pos
  | .free => allocationAt w x pos
  | .realloc => r ≠ 0 ∧ (allocationAt w x pos ∨ allocationAt v r pos)
  | .attrInit | .attrType | .attrDestroy => inSpan x 4 pos
  | .init | .lock | .trylock | .unlock | .destroy => inSpan x 40 pos
  | .create => inSpan x 8 pos
  | .join => inSpan (a.cpu.core.read .rsi) 8 pos
  | .memcpy | .memmove | .memset => inSpan x (a.cpu.core.read .rdx).toNat pos
  | .memcmp | .strlen => False

/-- For the modeled live allocations, abstract names correspond to disjoint,
backed, nonwrapping concrete storage. -/
def Heap.realized (h : Heap) (mem : Memory) : Prop :=
  (h.live.map Extent.name).Nodup ∧
  h.live.Pairwise (fun a b => a.disjoint b = true) ∧
  ∀ e ∈ h.live, fits e [] = true ∧
    (∃ block, SQLite.Allocator.OwnsAt scope h.history e.name block ∧ block.requested = e.size) ∧
    mem.Permitted .write e.addr.toNat e.size ∧ (mem.readBytes e.addr.toNat e.size).isSome = true

def copiedPrefix (w : World) (a b : State) : Prop :=
  let old := a.cpu.core.read .rdi
  let p := b.cpu.core.read .rax
  old ≠ 0 → p ≠ 0 → ∃ e bytes, w.heap.at? old = some e ∧
    let k := min e.size (a.cpu.core.read .rsi).toNat
    a.memory.readBytes old.toNat k = some bytes ∧ b.memory.readBytes p.toNat k = some bytes

/-- A completed-call lift. `hidden` is a separately fixed, callee-private
footprint (e.g. its stack and libc bookkeeping). Neither pre- nor post-call
live payloads may be hidden. Regions such as mutex storage must be owned
by the caller, and TLS, code, stack and resource layouts justified externally. -/
def Lift (resolve : Word → Option Symbol) (hidden : Nat → Prop)
    (handle : Option Word) (w : World) (a b : State) (sym : Symbol)
    (who : Name) (event : Event) (v : World) : Prop :=
  admit resolve handle w a b = some (sym, who, event, v) ∧
  w.heap.realized a.memory ∧ v.heap.realized b.memory ∧
  (sym = .realloc → copiedPrefix w a b) ∧
  (∀ e ∈ w.heap.live ++ v.heap.live, ∀ p, inSpan e.addr e.size p → ¬ hidden p) ∧
  ∀ p, ¬ hidden p → ¬ writes sym w v a b p →
    b.memory.bytes.get? p = a.memory.bytes.get? p ∧
    ∀ access, b.memory.permits access p = a.memory.permits access p

/-- Finite execution of one thread interspersed with completed imports.
Each callee footprint is specified at entry. The trace retains the symbol,
actor and event. Scheduling and the evidence for each lift are external. -/
inductive Segments (step : State → Except Refusal Result) (resolve : Word → Option Symbol)
    (hidden : State → Nat → Prop) (handle : Option Word) :
    World → State → List (Symbol × Name × Event) → World → State → Prop
  | done {w a} : Segments step resolve hidden handle w a [] w a
  | localRun {w a b k trace v c} :
      run step k a = .ok (.ok b) →
      Segments step resolve hidden handle w b trace v c →
      Segments step resolve hidden handle w a trace v c
  | external {w a b sym who event u trace v c} :
      Lift resolve (hidden a) handle w a b sym who event u →
      Segments step resolve hidden handle u b trace v c →
      Segments step resolve hidden handle w a ((sym, who, event) :: trace) v c

end Silmaril.Machine.MachineIR.External
