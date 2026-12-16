module

public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.RA.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Word

/-!
# Atomic operations on the shared Sail futex word

One request returns the old word. A strong compare-exchange succeeds exactly
on equality. All three operations take one scheduler tick. On TSO, any
required FIFO propagation precedes that tick.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word)
open CategoryTheory

/-- Compare-exchange acquires on success. The two exchanges are one-way ordered. -/
inductive Op where
  | cas (expected : Word)
  | exchangeAcquire
  | exchangeRelease
  deriving DecidableEq, Repr

structure Cmd where
  addr : Addr
  op : Op
  desired : Word
  deriving DecidableEq, Repr

abbrev api : Interface := ⟨Cmd, fun _ => Word⟩

/-- A CAS mismatch completes the request without changing the word. -/
def Cmd.succeeds (c : Cmd) (old : Word) : Bool :=
  match c.op with
  | .cas expected => old == expected
  | .exchangeAcquire | .exchangeRelease => true

def Cmd.releases (c : Cmd) : Bool := c.op == .exchangeRelease

def Cmd.acquires (c : Cmd) (old : Word) : Bool := c.succeeds old && !c.releases

def Cmd.next (c : Cmd) (old : Word) : Word :=
  if c.succeeds old then c.desired else old

/-- Little-endian bytes, in increasing address order. -/
def bytes (w : Word) : List Byte :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

def put (m : Mem) (a : Addr) (w : Word) : Mem := writeMem m a.val (bytes w)

/-- Shared-heap specification of the linearization point, including the frame. -/
def Update (m : Mem) (c : Cmd) (old : Word) (m' : Mem) : Prop :=
  Futex.readWord m c.addr = some old ∧ m' = put m c.addr (c.next old)

/-- Retain the operation and its ordering even when the old and new bits agree. -/
structure Event (T : Type) where
  thread : T
  cmd : Cmd
  old : Word
  deriving DecidableEq, Repr

variable {T : Type}

/-- The locked byte-machine event includes the x86 writeback on mismatch. -/
def Event.rmw (e : Event T) : XEvent T :=
  .rmw e.thread e.cmd.addr.val (bytes e.old) (bytes (e.cmd.next e.old))

def sc : Control.Handler api T (Event T) Mem :=
  fun t c old e m m' => e = ⟨t, c, old⟩ ∧ SCStep m e.rmw m'

def tso [DecidableEq T] : Control.Handler api T (Event T) (XState T) :=
  fun t c old e s s' => e = ⟨t, c, old⟩ ∧ XStep s e.rmw s'

/-- The normal three-state lock uses 0 (free), 1 (held), 2 (possibly contended). -/
def fast (a : Addr) : Cmd := ⟨a, .cas 0, 1⟩
def contend (a : Addr) : Cmd := ⟨a, .exchangeAcquire, 2⟩
def unlock (a : Addr) : Cmd := ⟨a, .exchangeRelease, 0⟩

/-! ## Release/acquire on the original Sail message history -/

/-- The release carried by the most recent modification of the word. -/
def prior (s : RA.State T) (a : Addr) : RA.View := RA.released s (s.latest a.val)

/-- One source timestamp for all four bytes. Neither the observer nor the
source's release view may be ahead of that timestamp on the word. -/
def coherent (s : RA.State T) (t : T) (a : Addr) : Prop :=
  ∀ x, RA.InSpan a.val 4 x → s.latest x = s.latest a.val ∧
    RA.join (s.view t) (prior s a) x ≤ s.latest x

/-- Sufficient invariant for consecutive updates of one allocated word.
There are arbitrarily late unused timestamps. -/
def Ready (a : Addr) (s : RA.State T) : Prop :=
  (∀ t, coherent s t a) ∧ ∀ n, ∃ k, n < k ∧ s.history k = none

/-- Acquire imports the predecessor. Only release publishes the issuer's
view. Every successful RMW carries forward the preceding release sequence. -/
def commit [DecidableEq T] (s : RA.State T) (e : Event T) (k : Nat) : RA.State T :=
  let a := e.cmd.addr
  let bs := bytes e.cmd.desired
  let v := s.view e.thread
  let p := prior s a
  let both := RA.join v p
  let localView := RA.advance (if e.cmd.releases then v else both) a.val bs k
  let release := RA.advance (if e.cmd.releases then both else p) a.val bs k
  { s with
    history := Function.update s.history k (some ⟨entryByte a.val bs, release⟩)
    latest := RA.advance s.latest a.val bs k
    view := Function.update s.view e.thread localView
    trace := s.trace ++ [⟨e.rmw, fun _ => k⟩] }

/-- A failed CAS observes the word without importing a release or allocating a timestamp. -/
def miss [DecidableEq T] (s : RA.State T) (e : Event T) : RA.State T :=
  let a := e.cmd.addr.val
  { s with
    view := Function.update s.view e.thread (RA.advance (s.view e.thread) a (bytes e.old) (s.latest a))
    trace := s.trace ++ [⟨e.rmw, fun _ => s.latest a⟩] }

def ra [DecidableEq T] : Control.Handler api T (Event T) (RA.State T) :=
  fun t c old e s s' =>
    e = ⟨t, c, old⟩ ∧ Futex.readWord (RA.finalMem s) c.addr = some old ∧ coherent s t c.addr ∧
    if c.succeeds old then
      ∃ k, s.history k = none ∧ s.latest c.addr.val < k ∧ s' = commit s e k
    else s' = miss s e

/-! ## Joint handlers -/

abbrev iface := Extension.sum V2.X86.x86Interface api
abbrev Model (T : Type) := Extension.Extended V2.X86.x86Interface api T (XEvent T) (Event T)

def forget (T : Type) : Model T ⥤ Extension.Model V2.X86.x86Interface T (XEvent T) :=
  Extension.forget V2.X86.x86Interface api T (XEvent T) (Event T)

def forgetStep : StepCat.StepModel iface ⥤ StepCat.StepModel V2.X86.x86Interface :=
  Extension.forgetStep V2.X86.x86Interface api

def forgetImpl : MonadImpl.MonadImpl iface ⥤ MonadImpl.MonadImpl V2.X86.x86Interface :=
  Extension.forgetImpl V2.X86.x86Interface api

def scModel (T : Type) : Model T :=
  ⟨⟨Mem, Control.sc, Control.noEnv⟩, sc⟩

def tsoModel (T : Type) [DecidableEq T] : Model T :=
  ⟨⟨XState T, Control.tso, XFlush⟩, tso⟩

def raModel (T : Type) [DecidableEq T] : Model T :=
  ⟨⟨RA.State T, RA.handler, RA.noEnv⟩, ra⟩

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord
