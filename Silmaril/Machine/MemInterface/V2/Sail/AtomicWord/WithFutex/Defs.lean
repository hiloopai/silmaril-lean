module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Models

/-!
# Atomic updates and futex operations on the same heap

Only runnable callers issue a new request. A pending or selected waiter
must resume first. The fragment below has no private steps.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word)
open V2.X86 (x86Interface)
open CategoryTheory

abbrev ops := Extension.sum api Futex.interface
abbrev interface := Extension.sum x86Interface ops
abbrev Extra (T : Type) := Event T ⊕ Futex.Event T
abbrev Joint (T : Type) := Extension.Extended x86Interface ops T (XEvent T) (Extra T)

def forget (T : Type) : Joint T ⥤ Extension.Model x86Interface T (XEvent T) :=
  Extension.forget x86Interface ops T (XEvent T) (Extra T)

variable {T : Type}

/-- Keep the original handlers and independent environment. No private copy
of the lock word is allocated. -/
def extend [DecidableEq T] (M : Model T) (shared : M.base.State → Mem) : Joint T where
  base := (Futex.extend M.base shared).base
  extra := (Futex.extend ⟨M.base.State, M.extra, M.base.env⟩ shared).handle

/-- Block silent computation too. Memory and atomic requests both use the
gate from `Futex.extend`. The event tags keep ordinary memory on the left. -/
def run [DecidableEq T] {Q : Type} (M : Model T) (shared : M.base.State → Mem)
    (P : Control.Program interface T Q) :
    Cslib.LTS (Q × (M.base.State × Futex.Slots T)) (Control.Tick T (XEvent T ⊕ Extra T)) where
  Tr x z y := (P.run (extend M shared).handle (extend M shared).base.env).Tr x z y ∧
    match z with
    | .silent t => Futex.enabled t x.2
    | _ => True

def scModel (T : Type) [DecidableEq T] : Joint T := extend (AtomicWord.scModel T) id
def tsoModel (T : Type) [DecidableEq T] : Joint T := extend (AtomicWord.tsoModel T) XState.memory
def raModel (T : Type) [DecidableEq T] : Joint T := extend (AtomicWord.raModel T) RA.finalMem

/-! ## Representative normal lock fragment -/

inductive PC where
  | start | slow | wait | blocked | held | wake | done
  deriving DecidableEq, Repr

/-- Return from wait only licenses a retry. Ownership requires reading zero. -/
inductive Call (a : Addr) : PC → (c : interface.Cmd) → interface.Reply c → PC → Prop
  | fast (w : Word) : Call a .start (.inr (.inl (fast a))) w (if w = 0 then .held else .slow)
  | slow (w : Word) : Call a .slow (.inr (.inl (contend a))) w (if w = 0 then .held else .wait)
  | pending : Call a .wait (.inr (.inr (.wait a 2))) .pending .blocked
  | mismatch : Call a .wait (.inr (.inr (.wait a 2))) .mismatch .slow
  | resume : Call a .blocked (.inr (.inr .resume)) () .slow
  | unlock (w : Word) : Call a .held (.inr (.inl (unlock a))) w (if w = 2 then .wake else .done)
  | wake (count : Nat) : Call a .wake (.inr (.inr (.wake a 1))) count .done

def fragment (a : Addr) : Control.Program interface T PC where
  silent _ _ _ := False
  issue q _ c r q' := Call a q c r q'

/-- A finite prefix of interleaved copies of the fragment, all on the same word. -/
def Reaches [DecidableEq T] (M : Model T) (shared : M.base.State → Mem) (a : Addr)
    (start : M.base.State) (q : T → PC) : Prop :=
  ∃ zs s, (run M shared (fragment a).interleave).MTr
    ((fun _ => .start), start, Futex.empty) zs (q, s)

def Exclusive (q : T → PC) : Prop := ∀ t u, q t = .held → q u = .held → t = u

def pcs (left right : PC) : Bool → PC := fun t => if t then right else left

/-- Thread false acquires first. Thread true marks contention and waits,
then wakes and acquires by retrying. -/
def schedule (a : Addr) : List (Control.Tick Bool (XEvent Bool ⊕ Extra Bool)) :=
  [.effect false (.inr (.inl ⟨false, fast a, 0⟩)),
   .effect true (.inr (.inl ⟨true, fast a, 1⟩)),
   .effect true (.inr (.inl ⟨true, contend a, 1⟩)),
   .effect true (.inr (.inr (.wait true a 2 .pending))),
   .effect false (.inr (.inl ⟨false, unlock a, 2⟩)),
   .effect false (.inr (.inr (.wake false a 1 1))),
   .effect true (.inr (.inr (.resume true a .woken))),
   .effect true (.inr (.inl ⟨true, contend a, 0⟩))]

/-- Exact scheduler ticks and control endpoints, with no waiters left. -/
def Handoff (M : Model Bool) (shared : M.base.State → Mem) (a : Addr) (s s' : M.base.State) : Prop :=
  (run M shared (fragment a).interleave).MTr
    (pcs .start .start, s, Futex.empty) (schedule a) (pcs .done .held, s', Futex.empty)

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex
