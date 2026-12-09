module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Concurrent.Defs
import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Concurrent

/-!
# SC bridge, two threads: theorems

Relates parallel composition of program orders (Kavanagh–Brookes, arXiv:1711.00931v4,
§3.2 `P₁ ∥ P₂`) to `Silmaril.Memory.shuffles`, and the two-thread SC interface
`Silmaril.Memory.Concurrent Silmaril.Memory.SC.Step` to Def. 2.3. Proofs are in
`Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Concurrent`.

PROVED (standard axioms only):

* `par_of_mem_shuffles` / `mem_shuffles_of_par`: the SC linearisations of `P₁ ∥ P₂`
  are exactly the shuffles of SC linearisations of `P₁` and of `P₂`.
* `map_eventAct_of_chain`: a linearisation of `chain l` lists `l`'s actions in order;
  `execution_congr`: SC executability depends only on those actions.
* `concurrent_iff_tso`: `Concurrent SC.Step h l r` holds iff some strict total order
  extending `chain l ∥ chain r` is TSO-consistent from `h`.
* Store buffering: `sb_not_tso` (no such order exists for SB from the zero heap,
  derived from `Silmaril.Memory.SC.Litmus.store_buffering_forbidden`), while
  `sb_tso` exhibits the TSO-consistent order `y=0 < x=0 < x:=1 < y:=1`, which does
  not extend program order (`sb_tso_not_extends`).

Scope: finite traces and the two-thread interface only.
-/

public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.Memory (shuffles)

universe u v w

variable {Tid : Type v} {Addr Val : Type u}

/-- Shuffling SC linearisations of `P₁` and `P₂` linearises `P₁ ∥ P₂`. -/
theorem par_of_mem_shuffles {P₁ P₂ : Pomset.{w} (Act Addr Val)}
    {l r t : List (Silmaril.Memory.Event Tid Addr Val)}
    (L₁ : SCLinearization P₁ l) (L₂ : SCLinearization P₂ r) (h : t ∈ shuffles l r) :
    Nonempty (SCLinearization (Pomset.par P₁ P₂) t) :=
  Proofs.par_of_mem_shuffles L₁ L₂ h

/-- Every SC linearisation of `P₁ ∥ P₂` shuffles SC linearisations of `P₁` and `P₂`. -/
theorem mem_shuffles_of_par {P₁ P₂ : Pomset.{w} (Act Addr Val)}
    {t : List (Silmaril.Memory.Event Tid Addr Val)}
    (L : SCLinearization (Pomset.par P₁ P₂) t) :
    ∃ l r, t ∈ shuffles l r ∧ Nonempty (SCLinearization P₁ l) ∧
      Nonempty (SCLinearization P₂ r) :=
  Proofs.mem_shuffles_of_par L

/-- A linearisation of `chain l` lists the actions of `l` in order. -/
theorem map_eventAct_of_chain {l l' : List (Silmaril.Memory.Event Tid Addr Val)}
    (L : SCLinearization (chain l) l') : l'.map eventAct = l.map eventAct :=
  Proofs.map_eventAct_of_chain L

/-- SC executability depends only on the actions, not on thread identifiers. -/
theorem execution_congr [DecidableEq Addr] {es es' : List (Silmaril.Memory.Event Tid Addr Val)}
    {h : Addr → Val} (hm : es.map eventAct = es'.map eventAct)
    (he : ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h') :
    ∃ h', Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es' h' :=
  Proofs.execution_congr hm he

/-- **Two-thread SC outcomes.** `Concurrent SC.Step h l r` holds iff some strict total
order extending the program order `chain l ∥ chain r` is TSO-consistent from `h`. -/
theorem concurrent_iff_tso [DecidableEq Addr] {l r : List (Silmaril.Memory.Event Tid Addr Val)}
    {h : Addr → Val} :
    Silmaril.Memory.Concurrent Silmaril.Memory.SC.Step h l r ↔
      ∃ T : (Pomset.par (chain l) (chain r)).E → (Pomset.par (chain l) (chain r)).E → Prop,
        (∀ a b, a ≠ b → T a b ∨ T b a) ∧
        (∀ a b, (Pomset.par (chain l) (chain r)).lt a b → T a b) ∧
        TsoConsistent (Pomset.par (chain l) (chain r)) T (fun x => some (h x)) :=
  Proofs.concurrent_iff_tso

/-- Store buffering: no total order extending program order is TSO-consistent with
both loads reading the initial zero. -/
theorem sb_not_tso :
    ¬ ∃ T : sbOrder.E → sbOrder.E → Prop, (∀ a b, a ≠ b → T a b ∨ T b a) ∧
      (∀ a b, sbOrder.lt a b → T a b) ∧
      TsoConsistent sbOrder T (fun x => some (Silmaril.Memory.SC.Litmus.initial x)) :=
  Proofs.sb_not_tso

/-- … whereas the axioms allow the order `y=0 < x=0 < x:=1 < y:=1` … -/
theorem sb_tso :
    TsoConsistent sbOrder (fun a b => sbRank a < sbRank b)
      (fun x => some (Silmaril.Memory.SC.Litmus.initial x)) :=
  Proofs.sb_tso

/-- … which does not extend program order. -/
theorem sb_tso_not_extends : ¬ ∀ a b, sbOrder.lt a b → sbRank a < sbRank b :=
  Proofs.sb_tso_not_extends

end Silmaril.X86.MemoryModel.SparcTsoSC
