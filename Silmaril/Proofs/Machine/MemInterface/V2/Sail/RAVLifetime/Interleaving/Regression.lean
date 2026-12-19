module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving.Contracts

/-! Positive and negative clients of the two-worker bridge, using only its headers. -/

noncomputable section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving

open _root_.SSA (Thr St Val)
open _root_.SSA.RAV (Views wr)
open LifetimeOwnership (Event Cell Cut Offer Calls Ledger)
open Silmaril.X86.MemoryModel.Tso (Execution Byte Mem)
open SchedulerRA (value agrees)
variable {X : Type} [SSA.Nom.Nominal Nat X]

namespace TwoWorkers.Regression
open TwoWorkers
private def a : Bool × Byte := (false, 1)
private def b : Bool × Byte := (true, 3)
private def c : Bool × Byte := (false, 2)

/-- The middle write can come first, between the other two, or last. -/
theorem orders : Full [b, a, c] ∧ Full [a, b, c] ∧ Full [a, c, b] ∧ ¬ Full [c, b, a] := by
  unfold Full
  decide

/-- The middle write really occurs between the other two, with both lifetimes live. -/
theorem scheduled :
    ∃ q τ z, Execution Step (config (SSA.RAGhostFree.target DesignatedCode.program) blank)
        (binders (word [a, b, c])) (config τ z) ∧
      Execution (Offer 0) LegacyCode.source (word [a, b, c]) q ∧
      Execution Calls emptyHeap (word [a, b, c]) erasedHeap ∧ τ.Done (.num 2) ∧ z.mem = SSA.FMap.empty := by
  obtain ⟨q, τ, z, go, _, done, mem⟩ := interleaved orders.2.1
  obtain ⟨offers, calls, run, _⟩ := go.forget
  exact ⟨q, τ, z, project run, offers, calls, done, mem⟩

/-- Both choices give an empty binder. Their views and states distinguish them. -/
theorem ambiguous :
    ∃ v₁ v₂, Delta fromRAV ∅ v₁ ∧ Delta fromRAV ∅ v₂ ∧
      (v₁.2.view 20).ts 8 = 14 ∧ (v₂.2.view 21).ts 9 = 9 ∧
      RawStep pair fromRAV a v₁ ∧ RawStep pair fromRAV b v₂ ∧
      ¬ RawStep pair fromRAV a v₂ ∧ v₁ ≠ v₂ := by
  obtain ⟨m, _, ok⟩ := enter
  obtain ⟨r, here⟩ := ok.rav false
  have node : Pending fromRAV.1 (pair.put a) (fun _ => ravStore 8 2 r) := here
  obtain ⟨_, x, hx, k⟩ := (at_clock (i := false) ok rfl ⟨14, by decide⟩).2 (by decide)
  obtain ⟨_, y, hy, l⟩ := (at_clock (i := true) ok rfl ⟨9, by decide⟩).2 (by decide)
  have s := (unzip_step hx).2
  have t := (unzip_step hy).2
  have bad : ¬ RawStep pair fromRAV a y := fun z =>
    (show 21 ≠ 20 by decide) (unique_worker node z.1 t.1)
  exact ⟨x, y, ⟨s.1.1, s.1.2.1⟩, ⟨t.1.1, t.1.2.1⟩, k, l, s, t, bad, fun e => bad (e ▸ s)⟩

theorem no_reorder :
    ∃ m, start m ∧ ∀ us u, ¬ Trace (CheckedStep pair) (fromSail m) [c, a] us u := by
  obtain ⟨m, h, all⟩ := checked_prefix
  refine ⟨m, h, fun us u go => ?_⟩
  obtain ⟨_, _, _, order, _⟩ := (all [c, a] us u).1 go
  have streamEq := shuffle_iff.1 order false
  change [1, 2] = (2 : Byte) :: 1 :: _ at streamEq
  exact (show (1 : Byte) ≠ 2 by decide) (List.cons.inj streamEq).1

theorem wrong_payload (v : RAVState V) : ¬ RawStep pair fromRAV c v := by
  obtain ⟨_, _, ok⟩ := enter
  obtain ⟨r, here⟩ := ok.rav false
  have node : Pending fromRAV.1 (pair.put a) (fun _ => ravStore 8 2 r) := here
  rintro ⟨step, h⟩
  have good := seen_payload node step
  exact (show (1 : Nat) ≠ 2 by decide) (Val.num.inj (Option.some.inj (good.symm.trans h)))

open _root_.SSA (Mode)
open _root_.SSA.RAV (RPoolExits RPoolFaults mach)
open _root_.SSA.RAGhostFree (target)
open Silmaril.X86.MemoryModel.Tso (xembed)
open LifetimeOwnership (Buffered)
open RaceUB

/-- Both modes of the two restricted calculi apply to the same pair of typed terms. -/
theorem typed (μ : Mode) :
    SSA.Ref.CDerOn (SSA.Std.specs Nat) (SSA.Std.eff Nat) (SSA.Std.ax Nat) SSA.Ref.CRule.NoEqEffect
      (LegacyCode.judgment μ) ∧
    SSA.V029ee33c.Ref.CDerOn (SSA.Designated.SC.Std.specs Nat).lift (SSA.Vff77e904.SC.Std.eff Nat)
      (SSA.Designated.SC.Std.ax Nat) (fun _ => SSA.V029ee33c.Ref.CRule.NoEqEffectA1) (DesignatedCode.judgment μ) :=
  ⟨LegacyCode.derived μ, DesignatedCode.derived μ⟩

/-- The second worker cannot supply the returned byte, on any schedule. -/
theorem never_three (W : View) (g u : History) (B : Finset Nat) :
    ¬ RPoolFaults (mach Nat) (target DesignatedCode.program, Views.init W) g ∧
    ¬ RPoolExits (mach Nat) (target DesignatedCode.program, Views.init W) g B (.num 3) u :=
  ⟨DesignatedCode.no_faults W g, fun e => (by decide : 3 ≠ 2) (Val.num.inj (DesignatedCode.returns e))⟩

/-- Witness the exit, synchronized RA and a drained FIFO run for the middle schedule. -/
theorem all_models :
    let es := word [a, b, c]
    ∃ q s n, Execution (Offer 0) LegacyCode.source es q ∧
      RPoolExits (mach Nat) (target DesignatedCode.program, Views.init .zero) SSA.FMap.empty
        (es.filterMap Event.binder).toFinset (.num 2) SSA.FMap.empty ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial (fun _ => none))) (es.map Event.action) s ∧
      Execution Buffered (xembed (fun _ => none)) es (xembed n) ∧
      erasedHeap = q.ledger.heap (RA.finalMem s.bytes) ∧ erasedHeap = q.ledger.heap n := by
  obtain ⟨q, τ, z, go, _, ret, mem⟩ := interleaved orders.2.1
  have exit := exits (project go.forget.2.2.1) ret
  rw [binder_union, mem] at exit
  obtain ⟨⟨s, ra, h⟩, n, fifo, k⟩ := backings go
  exact ⟨q, s, n, go.forget.1, exit, ra, fifo, h, k⟩

end TwoWorkers.Regression

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Interleaving
