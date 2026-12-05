module

public import Silmaril.Process.Mt.MaurerPGA.Defs

/-!
A partial SQLite connection protocol. The config slice has the pinned SQLite 3.54.1
link-time layout. The connection slice uses two logical bytes whose representation
in a real `sqlite3` object is a refinement obligation. The body contract allows any
output on the connection slice that leaves an open connection valid.

The concurrent client uses a nonnull normal mutex. The null path of the mutex
wrappers is available as a separate action for callers with exclusive access.
The pinned `sqlite3_enable_shared_cache` leaf performs a raw four-byte store.
This connection protocol leaves that slot unchanged.
-/

@[expose] public section

namespace Silmaril.Process.Mt.MaurerSqlite

open Silmaril.Process.Mt.MaurerPGA Silmaril.Semantics
open Silmaril.Process.Mt.Csl Silmaril.Process.Mt.Csl.Proc
open Silmaril.X86 (Word)

inductive Handle where
  | config | db
  deriving DecidableEq

def size : Handle → Nat
  | .config => 440
  | .db => 2

abbrev Layout := Placement size
abbrev ThreadState := State size Unit

/-- Link-time VA from `Elf.Corpus.SqliteStateOps.configBase`. The process region
is below the ELF region in the dependency graph. -/
def configBase : Nat := 0x10f5c0

def sharedCache : Span size := ⟨.config, 0x14c, 4, by decide, by decide⟩

def mutexEnterCallback : Span size := ⟨.config, 0x80, 8, by decide, by decide⟩

def mutexLeaveCallback : Span size := ⟨.config, 0x90, 8, by decide, by decide⟩

def lifecycle : Span size := ⟨.db, 0, 1, by decide, by decide⟩

def active : Span size := ⟨.db, 1, 1, by decide, by decide⟩

def dbFootprint : Set (Addr size) := { a | a.1 = .db }

def configAddresses (p : Layout) : Nat → Prop :=
  fun w => ∃ a : Addr size, a.1 = .config ∧ p.address a = w

/-- Raw little-endian store of the full C `int` value. Callers supply whatever
serialization the surrounding SQLite use requires. -/
def cacheStore (value : Word) : Action size Unit := .local (.store sharedCache (fun _ => value))

structure Mutexes where
  configMutex : Word
  dbMutex : Word
  configNonnull : configMutex ≠ 0
  dbNonnull : dbMutex ≠ 0
  distinct : configMutex ≠ dbMutex

/-- The pinned wrapper returns immediately on a null mutex. Nonnull calls
delegate to the chosen trusted callback, with the original pointer. -/
def mutexCall (call : Prim.Std) (mutex : Word) : Action size Unit :=
  if mutex = 0 then .local (.regs id (fun _ => true))
  else .prim call (fun _ => [mutex]) (fun r => r == 0)

def mutexEnter := mutexCall .mutexLock
def mutexLeave := mutexCall .mutexUnlock
def mutexTry := mutexCall .mutexTrylock

/-- The connection abstraction has an open tag and one byte of active state.
A closed connection has no active statements. -/
def ValidConnection (tag count : Byte) : Prop := tag = 1 ∨ tag = 0 ∧ count = 0

def DbSafe (p : Layout) (m : Memory) : Prop :=
  ∃ tag count, p.bytes m lifecycle.start = some tag ∧ p.bytes m active.start = some count ∧
    ValidConnection tag count

def DbOpen (p : Layout) (m : Memory) : Prop := p.bytes m lifecycle.start = some 1

def dbBody : LibFn size Unit where
  footprint := dbFootprint
  post _ _ before _ after _ _ :=
    before ⟨lifecycle.start, rfl⟩ = some 1 ∧
    after ⟨lifecycle.start, rfl⟩ = some 1 ∧ ∃ count, after ⟨active.start, rfl⟩ = some count

/-- One operation per thread. A positive test skips the body on a closed
connection. The final idle cursor is a silent PGA zero jump. -/
def program (locks : Mutexes) : PGA.Seq (Action size Unit) :=
  .finite [.basic (mutexEnter locks.dbMutex), .posTest (.local (.load 0 lifecycle (· == 1))),
    .basic (.lib dbBody), .basic (mutexLeave locks.dbMutex), .jump 0]

inductive Phase where
  | enter | guard | body | leave | idle
  deriving DecidableEq

def Phase.pc : Phase → Nat
  | .enter => 0 | .guard => 1 | .body => 2 | .leave => 3 | .idle => 4

def Phase.inside : Phase → Prop
  | .guard | .body | .leave => True
  | _ => False

instance (phase : Phase) : Decidable phase.inside :=
  by cases phase <;> unfold Phase.inside <;> infer_instance

noncomputable def atPhase (p : Layout) (locks : Mutexes) (phase : Phase)
    (regs : Registers) : ThreadState :=
  ⟨p, regs, cursorEquiv (PGA.extractAt (program locks) phase.pc)⟩

def loaded (regs : Registers) (bs : List Byte) : Registers :=
  Function.update regs 0 (BitVec.ofNat 64 (decLE bs))

def checked (bs : List Byte) : Phase := if (BitVec.ofNat 64 (decLE bs) : Word) == 1 then .body else .leave

/-- Outcomes at the protocol's five residual cursors. The guard uses the
ordinary mapped byte read and the body uses the same library cut as the ISA. -/
noncomputable def phaseOut (p : Layout) (locks : Mutexes) (t : Nat) (m : Memory)
    (phase : Phase) (regs : Registers) (o : UOut ThreadState Unit) : Prop :=
  match phase with
  | .enter => o = .prim Prim.Std.mutexLock.id [locks.dbMutex] (fun _ => atPhase p locks .guard regs)
  | .guard =>
    match m.readBytes (p.address lifecycle.start) 1 with
    | none => o = .stop
    | some bs => o = .step (atPhase p locks (checked bs) (loaded regs bs))
        (some [lifecycle.event p .load]) m
  | .body => ∃ reply m', dbBody.effect t (atPhase p locks .body regs) m m' () () reply ∧
      o = .lib (atPhase p locks .leave regs) m' ()
  | .leave => o = .prim Prim.Std.mutexUnlock.id [locks.dbMutex] (fun _ => atPhase p locks .idle regs)
  | .idle => o = .step (atPhase p locks .idle regs) (some []) m

abbrev Config := MtCfg ThreadState Unit Memory

def base : Base Unit := Base.none Unit

noncomputable def initial (p : Layout) (locks : Mutexes) (n : Nat) (m : Memory) : Config where
  th t := if t < n then some ⟨.run (atPhase p locks .enter (fun _ => 0)), none⟩ else none
  ms := m
  ps := {}
  g := ()
  mt := decide (1 < n)
  status := none

/-- Replace only the caller's residual program. -/
noncomputable def advance (p : Layout) (locks : Mutexes) (C : Config) (t : Nat)
    (phase : Phase) (regs : Registers) : Config :=
  { C with th := setTh C.th t ⟨.run (atPhase p locks phase regs), none⟩ }

def owner (locks : Mutexes) (C : Config) : Option (Nat × Nat) :=
  C.ps.locks locks.dbMutex.toNat


def InPhase (p : Layout) (locks : Mutexes) (C : Config) (t : Nat) (phase : Phase) : Prop :=
  ∃ regs, C.th t = some ⟨.run (atPhase p locks phase regs), none⟩

def InCriticalSection (p : Layout) (locks : Mutexes) (C : Config) (t : Nat) : Prop :=
  ∃ phase, phase.inside ∧ InPhase p locks C t phase

def Safety (p : Layout) (locks : Mutexes) (m₀ : Memory) (C : Config) : Prop :=
  DbSafe p C.ms ∧ m₀.WritesWithin C.ms (fun w => ¬ configAddresses p w) ∧
    (∀ t, InPhase p locks C t .body → DbOpen p C.ms) ∧
    ∀ t u, InCriticalSection p locks C t → InCriticalSection p locks C u → t = u

/-- The phase form of the connection protocol. Memory and events are those
of the process, and the lock cell is the trusted primitive's lock-table cell. -/
inductive ProtocolStep (p : Layout) (locks : Mutexes) : Config → Config → Prop
  | enter {C t regs} (current : C.th t = some ⟨.run (atPhase p locks .enter regs), none⟩) (free : owner locks C = none) :
    ProtocolStep p locks C
      { advance p locks C t .guard regs with
        ps := ⟨upd C.ps.locks locks.dbMutex.toNat (some (t, 1))⟩ }
  | guard {C t regs bs} (current : C.th t = some ⟨.run (atPhase p locks .guard regs), none⟩)
      (read : C.ms.readBytes (p.address lifecycle.start) 1 = some bs) :
    ProtocolStep p locks C (advance p locks C t (checked bs) (loaded regs bs))
  | body {C t regs m' reply} (current : C.th t = some ⟨.run (atPhase p locks .body regs), none⟩)
      (cut : dbBody.effect t (atPhase p locks .body regs) C.ms m' () () reply) :
    ProtocolStep p locks C { advance p locks C t .leave regs with ms := m' }
  | leave {C t regs} (current : C.th t = some ⟨.run (atPhase p locks .leave regs), none⟩)
      (held : owner locks C = some (t, 1)) :
    ProtocolStep p locks C
      { advance p locks C t .idle regs with ps := ⟨upd C.ps.locks locks.dbMutex.toNat none⟩ }
  | idle {C t regs} (current : C.th t = some ⟨.run (atPhase p locks .idle regs), none⟩) :
    ProtocolStep p locks C C

/-- The start maps the lifecycle byte and supplies a valid connection image. -/
def InitialMemory (p : Layout) (m : Memory) : Prop :=
  DbSafe p m ∧ m.Permitted .read (p.address lifecycle.start) 1


structure ProtocolInvariant (p : Layout) (locks : Mutexes) (m₀ : Memory) (C : Config) : Prop where
  shape : ∀ t r, C.th t = some r → ∃ phase regs, r = ⟨.run (atPhase p locks phase regs), none⟩
  held : ∀ t phase, InPhase p locks C t phase → (phase.inside ↔ owner locks C = some (t, 1))
  occupant : ∀ t d, owner locks C = some (t, d) → InCriticalSection p locks C t
  live : C.status = none
  db : InitialMemory p C.ms
  frame : m₀.WritesWithin C.ms (fun w => ¬ configAddresses p w)
  openBody : ∀ t, InPhase p locks C t .body → DbOpen p C.ms


/-- The byte encoding reserves 256 for absent backing. -/
def byteView (m : Memory) : Drf.Mem :=
  fun a => ((m.bytes.get? a).map BitVec.toNat).getD 256

abbrev Control := Phase × Registers

/-- Byte-labelled SC/TSO/XL view of the protocol. Lock ownership is represented
by the calling phase. The acquire synchronizes only when no thread holds the
lock; the release and the engine return are synchronizing steps. -/
inductive BufferedLocal (p : Layout) (s : Control) : Drf.Lab → Control → Prop
  | guard (phase : s.1 = .guard) (tag : Byte) :
      BufferedLocal p s (.plain [(p.address lifecycle.start, tag.toNat)] [] false)
        (checked [tag], loaded s.2 [tag])
  | idle (phase : s.1 = .idle) : BufferedLocal p s (.plain [] [] false) s

inductive BufferedSync (p : Layout) (n : Nat) (t : Nat) (ts : Nat → Control) :
    List (Nat × Nat) → List (Nat × Nat) → (Nat → Control) → Prop
  | enter (phase : (ts t).1 = .enter) (free : ∀ u < n, ¬ (ts u).1.inside) :
      BufferedSync p n t ts [] [] (Drf.upd ts t (.guard, (ts t).2))
  | body (phase : (ts t).1 = .body) (count : Byte) :
      BufferedSync p n t ts [(p.address lifecycle.start, 1)] [(p.address active.start, count.toNat)]
        (Drf.upd ts t (.leave, (ts t).2))
  | leave (phase : (ts t).1 = .leave) :
      BufferedSync p n t ts [] [] (Drf.upd ts t (.idle, (ts t).2))

def system (p : Layout) (n : Nat) : Drf.Sys where
  St := Control
  loc _ := BufferedLocal p
  sync t ts := BufferedSync p n t ts

def bufferStart (p : Layout) (n : Nat) (m : Memory) : Drf.Cfg (system p n) :=
  ⟨fun t => (if t < n then .enter else .idle, fun _ => 0), byteView m⟩

noncomputable def recordAt (p : Layout) (locks : Mutexes) (s : Control) : TRec ThreadState :=
  ⟨.run (atPhase p locks s.1 s.2), none⟩

def Represents (p : Layout) (locks : Mutexes) (n : Nat) (C : Config)
    (D : Drf.Cfg (system p n)) : Prop :=
  (∀ t, C.th t = if t < n then some (recordAt p locks (D.ts t)) else none) ∧ byteView C.ms = D.mem

/-- Both connection bytes are owned exactly during the critical section. -/
def ownership {p : Layout} {n : Nat} (D : Drf.Cfg (system p n)) : Drf.Own :=
  fun t w => t < n ∧ (D.ts t).1.inside ∧ (w = p.address lifecycle.start ∨ w = p.address active.start)

def CertificateInvariant (p : Layout) (locks : Mutexes) (n : Nat) (m₀ : Memory)
    (D : Drf.Cfg (system p n)) (o : Drf.Own) : Prop :=
  o = ownership D ∧ ∃ C, MtReach (isa size Unit) sc Prim.table base (initial p locks n m₀) C ∧
    Represents p locks n C D


def mutexLayout (locks : Mutexes) : MutexLayout :=
  ⟨locks.dbMutex.toNat, addressLimit, Nat.le_of_lt locks.dbMutex.isLt⟩

/-- The protected resource contains the guard's mapping metadata and the two
connection bytes, with the values supplied by the process store. -/
def dbHeap (p : Layout) (m : Memory) : ResourceHeap Unit
  | .regions => some (.regions m.regions)
  | .byte a =>
    if a = p.address lifecycle.start ∨ a = p.address active.start then
      (m.bytes.get? a).map .byte
    else none
  | _ => none

def dbResource (p : Layout) (h : ResourceHeap Unit) : Prop :=
  ∃ m, InitialMemory p m ∧ h = dbHeap p m

def resourceInv (p : Layout) (locks : Mutexes) : HProp Loc (Val Unit) :=
  MutexInvariant (mutexLayout locks) (dbResource p)

def threadOwns (p : Layout) (locks : Mutexes) (t : Nat) (phase : Phase)
    (h : ResourceHeap Unit) : Prop :=
  if phase.inside then ∃ B, dbResource p B ∧ h = (mutexLayout locks).inside t B
  else h = (mutexLayout locks).waiting t

def threadInvariant (p : Layout) (locks : Mutexes) (t : Nat)
    (r : TRec ThreadState) (h : ResourceHeap Unit) : Prop :=
  ∃ phase regs, r = recordAt p locks (phase, regs) ∧ threadOwns p locks t phase h

def post (_ : Nat) (_ : TRec ThreadState) (_ : ResourceHeap Unit) : Prop := True


end Silmaril.Process.Mt.MaurerSqlite
