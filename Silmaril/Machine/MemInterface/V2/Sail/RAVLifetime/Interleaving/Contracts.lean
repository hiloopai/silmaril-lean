module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.ContractDefs
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.ExampleThms
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Native
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.LegacyContract
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.DesignatedContract

/-! # The double fork in Neel Krishnaswami's CSL

Both terms are derived independently. The designated judgment controls arbitrary
raw RAV exits. The legacy judgment certifies the Sail backing memories on any
offered word. See the [guide](../../../../../../../docs/ssa/guides/sail-interleavings.md). -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers

open _root_.SSA (Val Mode)
open _root_.SSA.RAV (RPoolExits RPoolFaults Views mach)
open _root_.SSA.RAGhostFree (target)
open LifetimeOwnership RaceUB
open Silmaril.X86.MemoryModel.Tso (Execution Mem xembed)

namespace DesignatedCode
open SSA.NativeRunContracts
open SSA.Designated.SC.Std (thr specs ax)
open SSA.Vff77e904.SC.Std (eff)
open SSA.V029ee33c.Ref (CDerOn CRule)

/-- Both modes, under the standard equation-effect restriction. -/
theorem derived (μ : Mode) :
    CDerOn (specs Nat).lift (eff Nat) (ax Nat) (fun _ => CRule.NoEqEffectA1) (judgment μ) :=
  Proofs.Current.derived μ

/-- Native validity in the mathematical SC run model, including its effect contract. -/
theorem native (μ : Mode) : (validContract (sc (thr Nat)) (judgment μ)).Valid :=
  Proofs.Current.native μ

/-- No restriction on the initial history, view, scheduler or fresh names. -/
theorem no_faults (V : View) (g : History) :
    ¬ RPoolFaults (mach Nat) (target program, Views.init V) g :=
  Proofs.Current.no_faults V g

/-- Every actual raw exit returns 2, even outside the interleaving window. -/
theorem returns {V : View} {g m : History} {B : Finset Nat} {x : Val Nat}
    (go : RPoolExits (mach Nat) (target program, Views.init V) g B x m) :
    x = Val.num 2 :=
  Proofs.Current.returns go

end DesignatedCode

namespace LegacyCode

/-- Legacy derivation in both modes without the equation-effect rule. -/
theorem derived (μ : Mode) :
    SSA.Ref.CDerOn (SSA.Std.specs Nat) (SSA.Std.eff Nat) (SSA.Std.ax Nat) SSA.Ref.CRule.NoEqEffect
      (judgment μ) :=
  Proofs.Old.derived μ

/-- Ownership at the actual closed entry, even with a passive initial heap. -/
theorem certified (g : SSA.Heap Nat) : SSA.RAModelBridge.Certified 0 (entryAt g) :=
  Proofs.Old.certified g

/-- On a fixed offered word, compare the same ledger-visible final heap in both directions. -/
theorem memory_models {g : SSA.Heap Nat} {es : List Event} {p q : Cut (Val Nat)} {m : Mem} {h : Alloc.Heap}
    (start : p.site = MixedScheduler.site (entryAt g)) (eq : SchedulerRA.agrees (p.ledger.heap m).bytes g)
    (offers : Execution (Offer 0) p es q) :
    ((∃ s, Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m)) (es.map Event.action) s ∧
      h = q.ledger.heap (RA.finalMem s.bytes)) ↔ Execution Calls (p.ledger.heap m) es h) ∧
    ((∃ n, Execution Buffered (xembed m) es (xembed n) ∧ h = q.ledger.heap n) ↔
      Execution Calls (p.ledger.heap m) es h) :=
  Proofs.Old.memory_models start eq offers

end LegacyCode

/-- Apply both comparisons to any coupled prefix from the example's entries. -/
theorem backings {es : List Event} {q : Cut (Val Nat)} {h : Alloc.Heap} {τ : Pool (Val Nat)} {z : Data}
    (go : Coupled LegacyCode.source emptyHeap (target DesignatedCode.program) blank es q h τ z) :
    (∃ s, Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial (fun _ => none)))
      (es.map Event.action) s ∧ h = q.ledger.heap (RA.finalMem s.bytes)) ∧
    (∃ n, Execution Buffered (xembed (fun _ => none)) es (xembed n) ∧ h = q.ledger.heap n) := by
  obtain ⟨a, b⟩ := LegacyCode.memory_models (p := LegacyCode.source) (h := h) (m := fun _ => none)
    rfl initial_agreement go.forget.1
  exact ⟨a.2 go.forget.2.1, b.2 go.forget.2.1⟩

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.TwoWorkers
