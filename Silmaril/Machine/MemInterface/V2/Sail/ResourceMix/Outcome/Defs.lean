module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Heap.Defs

/-! # Defined prefixes, first undefined calls and diagnostic errors -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Outcome

open Control

variable {I A : Interface.{0, 0}} {T E F S Q : Type}

inductive Failure where
  | ub | error
  deriving DecidableEq, Repr

/-- Some APIs have typed fault markers. Others (e.g. a C void call)
diagnose misuse at issue and have no reply at all. -/
structure Classifier (I : Interface.{0, 0}) (T E S : Type) where
  event : E → Option Failure
  offer : T → I.Cmd → S → Failure → Prop

def events (f : E → Option Failure) : Classifier I T E S :=
  ⟨f, fun _ _ _ _ => False⟩

def add (c : Classifier I T E S) (d : Classifier A T F S) :
    Classifier (Extension.sum I A) T (E ⊕ F) S :=
  ⟨Sum.elim c.event d.event, fun t => Sum.elim (c.offer t) (d.offer t)⟩

def allocation {α : Type} : Except Alloc.Fault α → Option Failure
  | .ok _ => none
  | .error (.ub _) => some .ub
  | .error .overflow => some .error

def heap : Classifier (Extension.sum Alloc.memory Alloc.api) T
    (Alloc.Record Alloc.memory T ⊕ Alloc.Event T) S :=
  add (events fun e => allocation e.2.2) (events fun e => allocation e.2.2)

def mutex : Classifier Mutex.api T (Mutex.Event T) S := events fun _ => none

def sqlite [DecidableEq T] (mode : SQLiteMutex.Mode) :
    Classifier SQLiteMutex.api T (SQLiteMutex.Event T) (Alloc.Heap × SQLiteMutex.State T × Unit) where
  event _ := none
  offer t c s f := ∃ a, match SQLiteMutex.step mode a s.2.1 t c with
    | .ub _ => f = .ub
    | .error _ => f = .error
    | .done .. | .blocked => False

def bulk (m : Bulk.Mask) : Classifier (bulkAPI m) T (bulkEvent T) S :=
  events fun e => match e.2.2.2 with
    | .ok _ => none
    | .ub _ => some .ub
    | .error => some .error

variable (M : Extension.Model I T E) (D : Classifier I T E M.State) (P : Program I T Q)

/-- Every event in the prefix must be defined. No fairness or completion test. -/
def defined (x : Q × M.State) (es : List E) (y : Q × M.State) : Prop :=
  Visible.Runs (P.run M.handle M.env) x es y ∧ ∀ e ∈ es, D.event e = none

/-- A speculative reply witnesses that control is issuing this command.
It need not admit a continuation on a fault marker. -/
def first (f : Failure) (x : Q × M.State) (pre : List E) (t : T) (c : I.Cmd) : Prop :=
  ∃ q s r q', defined M D P x pre (q, s) ∧ P.issue q t c r q' ∧
    (D.offer t c s f ∨ ∃ v e u, M.handle t c v e s u ∧ D.event e = some f)

/-- Only possible UB makes observations unconstrained. Errors remain
separately observable via `first .error`. Blocking alone does neither. -/
def allows (x : Q × M.State) (es : List E) (y : Q × M.State) : Prop :=
  (∃ pre t c, first M D P .ub x pre t c) ∨ defined M D P x es y

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Outcome
