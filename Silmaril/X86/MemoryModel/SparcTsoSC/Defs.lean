module

public import Silmaril.X86.MemoryModel.Tso.Defs
public import Silmaril.Semantics.SparcTso.Axioms.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# SC bridge for the SPARC TSO axioms: definitions

Relates Kavanagh–Brookes, *A Denotational Semantics for SPARC TSO*
(arXiv:1711.00931v4), Def. 2.3 (`Silmaril.Semantics.SparcTso.TsoConsistent`) to the
existing word-granular sequentially consistent heap model `Silmaril.Memory.SC.Step`
(re-exported by `Silmaril.X86.MemoryModel.Tso`). The paper itself only describes
sequential consistency informally (§1: "memory actions operate atomically on a
global state, and a read is guaranteed to observe the value most recently written
to that location globally"); this bridge makes that reading precise for
linearisations of program orders.

* `eventAct` sends an SC event to its paper action: `load t x v ↦ x = v`,
  `store t x v ↦ x := v`, `fence t ↦ δ`. The thread identifier is dropped: in the
  paper threads are implicit in the program order.
* `SCLinearization P es` lists the events of the pomset `P` in the order of the
  finite SC trace `es`, with matching labels, *and extending `<_P`*. Its order
  `SCLinearization.order` is the total order the bridge proves TSO-consistent.
* `StoreAt`, `LatestIs` and `ReadsLatest` state, on lists, that every load returns
  the value of the latest earlier store to its location, or the initial heap's
  value when there is none.

Scope: finite program orders and finite traces only; initial states are total
heaps `h`, seen by the axioms as `fun x => some (h x)`. Neither the paper's
axioms nor `Silmaril.Memory.SC` has read-modify-write events, so RMW is absent on
both sides. Fork and join are not events: they appear only as shape of `<_P`.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u v w

variable {Tid : Type v} {Addr Val : Type u}

/-- The paper action of an SC event; the thread identifier is dropped. -/
def eventAct : Silmaril.Memory.Event Tid Addr Val → Act Addr Val
  | .load _ x v => .read x v
  | .store _ x v => .write x v
  | .fence _ => .skip

/-- The events of `P` listed in the order of the SC trace `es`: labels match
through `eventAct`, and the listing extends the program order `<_P`. -/
structure SCLinearization (P : Pomset.{w} (Act Addr Val))
    (es : List (Silmaril.Memory.Event Tid Addr Val)) where
  /-- Position `i` of the trace is the event `enum i` of `P`. -/
  enum : Fin es.length ≃ P.E
  label_enum : ∀ i, P.label (enum i) = eventAct (es.get i)
  extends_po : ∀ i j, P.lt (enum i) (enum j) → i < j

/-- The total order on the events of `P` given by their trace positions. -/
def SCLinearization.order {P : Pomset.{w} (Act Addr Val)}
    {es : List (Silmaril.Memory.Event Tid Addr Val)} (L : SCLinearization P es)
    (a b : P.E) : Prop :=
  L.enum.symm a < L.enum.symm b

/-- Position `j` of `es` is a store to `x`. -/
def StoreAt (es : List (Silmaril.Memory.Event Tid Addr Val)) (j : ℕ) (x : Addr) : Prop :=
  ∃ t v, es[j]? = some (.store t x v)

/-- Before position `i` of `es`, the latest store to `x` writes `v`; or there is no
such store and the initial heap holds `v` at `x`. -/
def LatestIs (es : List (Silmaril.Memory.Event Tid Addr Val)) (h : Addr → Val) (i : ℕ)
    (x : Addr) (v : Val) : Prop :=
  (∃ j < i, (∃ t, es[j]? = some (.store t x v)) ∧ ∀ k, j < k → k < i → ¬ StoreAt es k x) ∨
    ((∀ j < i, ¬ StoreAt es j x) ∧ h x = v)

/-- Every load of `es` returns the latest value written to its location (the
paper's informal SC read rule). -/
def ReadsLatest (es : List (Silmaril.Memory.Event Tid Addr Val)) (h : Addr → Val) : Prop :=
  ∀ i t x v, es[i]? = some (.load t x v) → LatestIs es h i x v

/-! ## The program order of Kavanagh–Brookes §2.2, as SC traces

`Example22.pomset` is `(x:=2 → x=2) ∥ (x:=3 → x=3)` with events
`0 : x:=2`, `1 : x=2`, `2 : x:=3`, `3 : x=3`. Threads are `Unit`: the bridge ignores them. -/

namespace Example22

open Silmaril.Memory (Event)

/-- The paper's linearisation `x:=2 < x:=3 < x=3 < x=2` as an SC trace. -/
abbrev linTrace : List (Event Unit Unit ℕ) :=
  [.store () () 2, .store () () 3, .load () () 3, .load () () 2]

/-- `linTrace` lists the events `0, 2, 3, 1` and extends the program order. -/
def lin : SCLinearization Example22.pomset linTrace where
  enum := (⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩ : Fin 4 ≃ Fin 4)
  label_enum := by decide
  extends_po := by decide

/-- The linearisation `x:=2 < x=2 < x:=3 < x=3` as an SC trace. -/
abbrev threadTrace : List (Event Unit Unit ℕ) :=
  [.store () () 2, .load () () 2, .store () () 3, .load () () 3]

/-- `threadTrace` lists the events `0, 1, 2, 3` and extends the program order. -/
def thread : SCLinearization Example22.pomset threadTrace where
  enum := Equiv.refl _
  label_enum := by decide
  extends_po := by decide

/-- The TSO-consistent total order `x=2 < x:=2 < x=3 < x:=3` of the paper, read as a
trace. It is not a linearisation: it reverses both program-order edges. -/
abbrev tsoTrace : List (Event Unit Unit ℕ) :=
  [.load () () 2, .store () () 2, .load () () 3, .store () () 3]

end Example22

end Silmaril.X86.MemoryModel.SparcTsoSC
