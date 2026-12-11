module

public import Silmaril.Process.Mt.Csl.Proc.Defs
public import Silmaril.Process.Mt.Drf.Defs
public import Silmaril.Process.Mt.Prim.Defs
public import Silmaril.Semantics.Maurer.Defs
public import Silmaril.Semantics.PGA.Thms

/-! PGA threads with private registers and shared, explicitly placed handle bytes. -/

@[expose] public section

namespace Silmaril.Process.Mt.MaurerPGA

open Silmaril.Semantics
open Silmaril.Elgot.ITree (Tree out vis ret)
open Silmaril.X86 (Word)
open Silmaril.X86.MemEvent (Event)

variable {H γ : Type} {size : H → Nat}

abbrev Addr (size : H → Nat) := (h : H) × Fin (size h)

/-- Each handle occupies a contiguous, non-wrapping byte range. Permissions and backing
belong to the process memory and are checked separately. -/
structure Placement (size : H → Nat) where
  base : H → Nat
  bounded : ∀ h, base h + size h ≤ addressLimit
  disjoint : ∀ h k, h ≠ k → base h + size h ≤ base k ∨ base k + size k ≤ base h

def Placement.address (p : Placement size) (a : Addr size) : Nat := p.base a.1 + a.2.val

noncomputable def Placement.decode (p : Placement size) (w : Nat) : Option (Addr size) :=
  open Classical in
  if h : ∃ a, p.address a = w then some (Classical.choose h) else none

def Placement.bytes (p : Placement size) (m : Memory) : Maurer.State (Addr size) (Option Byte) :=
  fun a => m.bytes.get? (p.address a)

def Placement.Agrees (p q : Placement size) (m m' : Memory) : Prop :=
  p.bytes m = q.bytes m' ∧
    ∀ access a, m.permits access (p.address a) = m'.permits access (q.address a)

/-- A statically bounded, nonempty span in one handle. -/
structure Span (size : H → Nat) where
  handle : H
  offset : Nat
  width : Nat
  positive : 0 < width
  fits : offset + width ≤ size handle

def Span.start (a : Span size) : Addr size := ⟨a.handle, ⟨a.offset, by have := a.fits; have := a.positive; omega⟩⟩

def Span.cell (a : Span size) (i : Fin a.width) : Addr size :=
  ⟨a.handle, ⟨a.offset + i.val, by have := a.fits; omega⟩⟩

def Span.footprint (a : Span size) : Set (Addr size) := Set.range a.cell

def Span.event (a : Span size) (p : Placement size) (kind : X86.MemEvent.Kind) : Event :=
  ⟨kind, p.address a.start, a.width, false⟩

abbrev Registers := Maurer.State Nat Word

/-- Engine cuts can inspect logical bytes in their declared footprint. The output relation
receives the corresponding logical view and constrains the reply and updated bytes.
Every cut preserves the memory map and frames all other bytes. -/
structure LibFn (size : H → Nat) (γ : Type) where
  footprint : Set (Addr size)
  post : Nat → Registers → (footprint → Option Byte) → γ →
    (footprint → Option Byte) → γ → Bool → Prop

inductive Local (size : H → Nat) where
  | regs (op : Maurer.Op Nat Word) (test : Maurer.Test Nat Word)
  | load (dst : Nat) (span : Span size) (test : Word → Bool)
  | store (span : Span size) (value : Registers → Word)

def Local.footprint : Local size → Set (Addr size)
  | .regs .. => ∅
  | .load _ a _ | .store a _ => a.footprint

/-- The mapping obligation for a local instruction. Backing for loads is
obtained from the owned cells. -/
def Local.Permitted (p : Placement size) (m : Memory) : Local size → Prop
  | .regs .. => True
  | .load _ a _ => m.Permitted .read (p.address a.start) a.width
  | .store a _ => m.Permitted .write (p.address a.start) a.width


/-- The two insertion points are trusted primitives and partial library contracts. -/
inductive Action (size : H → Nat) (γ : Type) where
  | local (instruction : Local size)
  | prim (call : Prim.Std) (args : Registers → List Word) (test : Word → Bool)
  | lib (fn : LibFn size γ)

abbrev Thread (size : H → Nat) (γ : Type) := Tree (PGA.BoolEvent (Action size γ)) PUnit.{1}
abbrev Cursor (size : H → Nat) (γ : Type) := Shrink.{0} (Thread size γ)

noncomputable def cursorEquiv : Thread size γ ≃ Cursor size γ := equivShrink _

structure State (size : H → Nat) (γ : Type) where
  placement : Placement size
  regs : Registers
  cursor : Cursor size γ

def State.relocate (s : State size γ) (p : Placement size) : State size γ :=
  { s with placement := p }

noncomputable def State.resume (s : State size γ) (next : Bool → Thread size γ) (reply : Bool)
    (regs : Registers := s.regs) : State size γ :=
  ⟨s.placement, regs, cursorEquiv (next reply)⟩

noncomputable def start (p : Placement size) (prog : PGA.Seq (Action size γ))
    (regs : Registers := fun _ => 0) : State size γ :=
  ⟨p, regs, cursorEquiv (PGA.extract prog)⟩

/-- A plain effect is specified in handle coordinates before it is applied to
process memory. The observed load bytes supply the register value and PGA reply. -/
inductive Plain (size : H → Nat) where
  | regs (regs : Registers) (reply : Bool)
  | load (dst : Nat) (span : Span size) (test : Word → Bool)
  | store (span : Span size) (bytes : List Byte)

def Local.effect (regs : Registers) : Local size → Plain size
  | .regs op test => .regs (op regs) (test (op regs))
  | .load dst a test => .load dst a test
  | .store a value => .store a (le a.width (value regs))

def Plain.run (p : Placement size) (regs : Registers) (m : Memory) :
    Plain size → Option (Registers × Bool × List Event × Memory)
  | .regs rs reply => some (rs, reply, [], m)
  | .load dst a test => do
      let bs ← m.readBytes (p.address a.start) a.width
      let v := BitVec.ofNat 64 (decLE bs)
      return (Function.update regs dst v, test v, [a.event p .load], m)
  | .store a bs => do
      let m' ← m.writeBytes (p.address a.start) bs
      return (regs, true, [a.event p .store], m')

/-- The physical frame is the image of the logical footprint under placement. -/
def LibFn.effect (fn : LibFn size γ) (t : Nat) (s : State size γ) (m m' : Memory)
    (g g' : γ) (reply : Bool) : Prop :=
  m.WritesWithin m' (fun w => ∃ a ∈ fn.footprint, s.placement.address a = w) ∧
    fn.post t s.regs (fun a => s.placement.bytes m a.val) g
      (fun a => s.placement.bytes m' a.val) g' reply

/-- The head of the residual ITree, including silent divergence. -/
inductive Head (size : H → Nat) (γ : Type) where
  | done | silent
  | action (a : Action size γ) (next : Bool → Thread size γ)

noncomputable def head (c : Cursor size γ) : Head size γ :=
  let root := out (cursorEquiv.symm c)
  open Classical in
  if h : root.Dom then
    match root.get h with
    | .ret _ => .done
    | .vis (.action a) next => .action a next
  else .silent

noncomputable def actionStep (t : Nat) (s : State size γ) (m : Memory) (g : γ)
    (a : Action size γ) (next : Bool → Thread size γ) : UOut (State size γ) γ → Prop :=
  match a with
  | .local l => fun o =>
      match (l.effect s.regs).run s.placement s.regs m with
      | none => o = .stop
      | some (rs, reply, es, m') => o = .step (s.resume next reply rs) (some es) m'
  | .prim call args test => fun o =>
      o = .prim call.id (args s.regs) (fun r => s.resume next (test r))
  | .lib fn => fun o =>
      ∃ reply m' g', fn.effect t s m m' g g' reply ∧ o = .lib (s.resume next reply) m' g'

/-- PGA halt performs an ordinary thread exit, through the existing process kernel. -/
noncomputable def isa (size : H → Nat) (γ : Type) : UIsa γ where
  St := State size γ
  step t s m g o :=
    match head s.cursor with
    | .done => o = .sys nrExit [0] (fun _ => s) s
    | .silent => o = .step s (some []) m
    | .action a next => actionStep t s m g a next o

/-- Prefix the residual program with a private register action whose reply is
ignored. -/
noncomputable def State.prefixRegisters (s : State size γ) (op : Maurer.Op Nat Word) : State size γ :=
  let prefixed := vis (.action (.local (.regs op (fun _ => true))))
    (fun _ => cursorEquiv.symm s.cursor)
  { s with cursor := cursorEquiv prefixed }

def RegisterPair (t : Nat) (s : State size γ) (m : Memory) (g : γ)
    (first second : Maurer.Op Nat Word) (finish : State size γ) : Prop :=
  ∃ mid, (isa size γ).step t ((s.prefixRegisters second).prefixRegisters first) m g
      (.step mid (some []) m) ∧
    (isa size γ).step t mid m g (.step finish (some []) m)


/-- The owned physical locations of the logical footprint. -/
def Owns (p : Placement size) (h : Csl.Heap Csl.Proc.Loc (Csl.Proc.Val γ))
    (fp : Set (Addr size)) : Prop :=
  ∀ a ∈ fp, (h (.byte (p.address a))).isSome

abbrev ResourceHeap (γ : Type) := Csl.Heap Csl.Proc.Loc (Csl.Proc.Val γ)

def lockCell (a : Nat) (value : Option (Nat × Nat)) : ResourceHeap γ
  | .lock b => if b = a then some (.lock value) else none
  | _ => none

/-- Lock-table coordinates above `reserve` are reserved for CSL tokens.
The odd and even offsets distinguish the two token families. -/
structure MutexLayout where
  lock : Nat
  reserve : Nat
  below : lock ≤ reserve

def MutexLayout.waitToken (L : MutexLayout) (t : Nat) : Nat := L.reserve + 2 * t + 1

def MutexLayout.heldToken (L : MutexLayout) (t : Nat) : Nat := L.reserve + 2 * t + 2

noncomputable def MutexLayout.markers (L : MutexLayout) (except : Option Nat) : ResourceHeap γ
  | .lock b =>
    open Classical in
    if ∃ t, b = L.heldToken t ∧ some t ≠ except then some (.lock none) else none
  | _ => none

def MutexLayout.waiting (L : MutexLayout) (t : Nat) : ResourceHeap γ :=
  lockCell (L.waitToken t) none

def MutexLayout.inside (L : MutexLayout) (t : Nat) (payload : ResourceHeap γ) : ResourceHeap γ :=
  (lockCell (L.heldToken t) none).union payload

noncomputable def MutexLayout.free (L : MutexLayout) (payload : ResourceHeap γ) : ResourceHeap γ :=
  (lockCell L.lock none).union ((L.markers none).union payload)

noncomputable def MutexLayout.held (L : MutexLayout) (t : Nat) : ResourceHeap γ :=
  (lockCell L.lock (some (t, 1))).union ((L.waiting t).union (L.markers (some t)))

/-- The invariant retains the abstract lock cell. When held, it also owns
the owner's waiting token and every held token except the owner's. -/
def MutexInvariant (L : MutexLayout) (R : Csl.HProp Csl.Proc.Loc (Csl.Proc.Val γ))
    (h : ResourceHeap γ) : Prop :=
  (∃ payload, R payload ∧ h = L.free payload) ∨ ∃ t, h = L.held t

def setMutex (G : Csl.Proc.Glob γ) (a : Nat) (owner : Option (Nat × Nat)) : Csl.Proc.Glob γ :=
  { G with ps := ⟨upd G.ps.locks a owner⟩ }

/-- The normal mutex, in the CSL primitive interface. The arguments are the
first argument of the corresponding `Prim.table` operation. -/
def acquire : Csl.PrimSpec (Csl.Proc.Glob γ) where
  fault t args G := ∃ d, G.ps.locks (args.getD 0 0) = some (t, d)
  step t args G r G' := G.ps.locks (args.getD 0 0) = none ∧ r = 0 ∧
    G' = setMutex G (args.getD 0 0) (some (t, 1))

def release : Csl.PrimSpec (Csl.Proc.Glob γ) where
  fault t args G := G.ps.locks (args.getD 0 0) ≠ some (t, 1)
  step _ args G r G' := r = 0 ∧ G' = setMutex G (args.getD 0 0) none


/-- Relocate the first byte of a reported span. Event kind, width and ordering
are preserved. -/
noncomputable def relocateEvent (p q : Placement size) (e : Event) : Event :=
  { e with addr := ((p.decode e.addr).map q.address).getD e.addr }

/-- The SC replay obligation for a byte-labelled projection of handle-backed
code. A projection supplies its choice of synchronization metadata and byte
encoding, and replays projected SC steps from related reachable states. -/
structure DrfProjection (C₀ : MtCfg (State size γ) γ Memory) (base : Base γ)
    (S : Drf.Sys) (n : Nat) (D₀ : Drf.Cfg S) where
  relates : MtCfg (State size γ) γ Memory → Drf.Cfg S → Prop
  initial : relates C₀ D₀
  replay : ∀ {C D D'}, MtReach (isa size γ) sc Prim.table base C₀ C →
    relates C D → Drf.ScStep S n D D' →
    ∃ C', MtReach (isa size γ) sc Prim.table base C C' ∧ relates C' D'


end Silmaril.Process.Mt.MaurerPGA
