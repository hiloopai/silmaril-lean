module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Defs
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Basic
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Complete
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Examples

/-!
# SC bridge for the SPARC TSO axioms: theorems

Relates Def. 2.3 of Kavanagh–Brookes (arXiv:1711.00931v4,
`Silmaril.Semantics.SparcTso.TsoConsistent`) to the existing SC heap model
`Silmaril.Memory.SC.Step`. Proofs are in `Silmaril.Proofs.X86.MemoryModel.SparcTsoSC`.

PROVED (standard axioms only):

* `execution_iff_readsLatest`: an SC execution exists iff every load reads the latest
  earlier store (or the initial heap); `latestIs_final` describes the final heap.
* `tsoConsistent_iff_execution` (soundness and completeness on a given trace): for a
  finite trace listing the events of `P` in an order that extends `<_P`, that order
  is TSO-consistent from the total heap `h` iff the trace has an SC execution from `h`.
* `exists_execution_of_tsoConsistent` (completeness from orders): every strict total
  order on a finite program order that extends `<_P` and is TSO-consistent from `h` is
  the position order of an SC trace with an SC execution from `h`.
* `not_axVb`: under any order extending `<_P`, axiom Vb (TSO's early read of a
  buffered own write) never applies, so reads use the latest write.
* §2.2 examples: the linearisation `x:=2 < x:=3 < x=3 < x=2` is neither SC nor
  TSO-consistent; `x:=2 < x=2 < x:=3 < x=3` is both; the TSO-consistent order
  `x=2 < x:=2 < x=3 < x:=3`, which does not extend `<_P`, has no SC execution
  from any heap. Hence the hypothesis that the order extends `<_P` is needed, and
  an arbitrary linearisation is not an SC execution.

Not covered: infinite program orders and infinite executions, partial initial
states beyond `tsoConsistent_mono`, read-modify-write (absent from both the paper's
axioms and `Silmaril.Memory.SC`), the program-order denotation `P_PO` of §3.2, and
the two-thread `Concurrent` interface.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u v w

variable {Tid : Type v} {Addr Val : Type u}

/-! ## SC traces -/

/-- SC executions are exactly the traces whose loads read the latest store. -/
theorem execution_iff_readsLatest [DecidableEq Addr] {h : Addr → Val}
    {es : List (Silmaril.Memory.Event Tid Addr Val)} :
    (∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') ↔ ReadsLatest es h :=
  Proofs.execution_iff_readsLatest

/-- The final heap holds the latest store to each location, or the initial value. -/
theorem latestIs_final [DecidableEq Addr] {h h' : Addr → Val}
    {es : List (Silmaril.Memory.Event Tid Addr Val)}
    (he : Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') (x : Addr) :
    LatestIs es h es.length x (h' x) :=
  Proofs.latestIs_final he x

/-! ## The bridge -/

variable {P : Pomset.{w} (Act Addr Val)} {es : List (Silmaril.Memory.Event Tid Addr Val)}

/-- The pomset of an SC linearisation is a program order (Def. 2.2). -/
theorem SCLinearization.programOrder (L : SCLinearization P es) : ProgramOrder P :=
  Proofs.programOrder L

/-- An SC linearisation is a linearisation `es.map eventAct ∈ Lin(P)`. -/
theorem SCLinearization.isLinearization (L : SCLinearization P es) :
    P.IsLinearization (es.map eventAct) :=
  Proofs.isLinearization L

/-- Axiom Vb never witnesses a read under an order that extends `<_P`. -/
theorem not_axVb {T : P.E → P.E → Prop} (irrefl : ∀ a, ¬ T a a)
    (trans : ∀ {a b c}, T a b → T b c → T a c) (ext : ∀ a b, P.lt a b → T a b)
    {r : P.E} {x : Addr} {v : Val} (hr : P.label r = .read x v) : ¬ AxVb P T r x v :=
  Proofs.not_axVb irrefl trans ext hr

/-- For an SC linearisation, TSO-consistency of its order is the SC read rule. -/
theorem tsoConsistent_iff_readsLatest (L : SCLinearization P es) {h : Addr → Val} :
    TsoConsistent P L.order (fun x => some (h x)) ↔ ReadsLatest es h :=
  Proofs.tsoConsistent_iff_readsLatest L

/-- **The SC bridge.** A linearisation of a finite program order is TSO-consistent
from the total heap `h` iff it is an SC execution from `h`. -/
theorem tsoConsistent_iff_execution [DecidableEq Addr] (L : SCLinearization P es)
    {h : Addr → Val} :
    TsoConsistent P L.order (fun x => some (h x)) ↔
      ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' :=
  (tsoConsistent_iff_readsLatest L).trans execution_iff_readsLatest.symm

/-- Def. 2.3 is monotone in the initial state. -/
theorem tsoConsistent_mono {T : P.E → P.E → Prop} {σ σ' : Addr → Option Val}
    (hc : TsoConsistent P T σ) (hσ : ∀ x v, σ x = some v → σ' x = some v) :
    TsoConsistent P T σ' :=
  Proofs.tsoConsistent_mono hc hσ

/-- Partial initial states: consistency from `σ` gives an SC execution from every
total heap that extends `σ`. -/
theorem execution_of_tsoConsistent [DecidableEq Addr] (L : SCLinearization P es)
    {σ : Addr → Option Val} (hc : TsoConsistent P L.order σ) {h : Addr → Val}
    (hσ : ∀ x v, σ x = some v → h x = v) :
    ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' :=
  (tsoConsistent_iff_execution L).mp
    (tsoConsistent_mono hc fun x v hx => congrArg some (hσ x v hx))

/-- **Completeness from orders.** A strict total order that extends a finite program
order and is TSO-consistent from `h` lists the events of an SC trace (with the
supplied thread identifiers) that has an SC execution from `h`. -/
theorem exists_execution_of_tsoConsistent [DecidableEq Addr] [Finite P.E]
    (po : ProgramOrder P) (tid : P.E → Tid) {T : P.E → P.E → Prop}
    (total : ∀ a b, a ≠ b → T a b ∨ T b a) (ext : ∀ a b, P.lt a b → T a b)
    {h : Addr → Val} (hc : TsoConsistent P T (fun x => some (h x))) :
    ∃ (es : List (Silmaril.Memory.Event Tid Addr Val)) (L : SCLinearization P es),
      (∀ a b, L.order a b ↔ T a b) ∧
        ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' :=
  Proofs.exists_execution_of_tsoConsistent po.po tid total ext hc

/-! ## The §2.2 example -/

namespace Example22

theorem lin_order (a b : Semantics.SparcTso.Example22.pomset.E) :
    lin.order a b ↔ Semantics.SparcTso.Example22.rankLin a <
      Semantics.SparcTso.Example22.rankLin b :=
  Proofs.example22_lin_order a b

/-- The paper's linearisation `x:=2 < x:=3 < x=3 < x=2` has no SC execution … -/
theorem lin_not_sc (h : Unit → ℕ) :
    ¬ ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h linTrace h' :=
  Proofs.example22_lin_not_sc h

/-- … so, through the bridge, it is not TSO-consistent (the paper's Va failure). -/
theorem lin_not_tso (h : Unit → ℕ) :
    ¬ TsoConsistent Semantics.SparcTso.Example22.pomset lin.order (fun x => some (h x)) :=
  Proofs.example22_lin_not_tso h

/-- The linearisation `x:=2 < x=2 < x:=3 < x=3` runs under SC from every heap … -/
theorem thread_sc (h : Unit → ℕ) :
    ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h threadTrace h' :=
  Proofs.example22_thread_sc h

/-- … and is therefore TSO-consistent from every total heap. -/
theorem thread_tso (h : Unit → ℕ) :
    TsoConsistent Semantics.SparcTso.Example22.pomset thread.order (fun x => some (h x)) :=
  Proofs.example22_thread_tso h

/-- The TSO-consistent order `x=2 < x:=2 < x=3 < x:=3` (`Example22.tso`), which does
not extend program order, has no SC execution from any heap. -/
theorem tsoTrace_not_sc (h : Unit → ℕ) :
    ¬ ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h tsoTrace h' :=
  Proofs.example22_tsoTrace_not_sc h

end Example22

end Silmaril.X86.MemoryModel.SparcTsoSC
