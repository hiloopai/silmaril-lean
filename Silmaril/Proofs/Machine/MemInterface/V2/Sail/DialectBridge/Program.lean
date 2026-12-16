module

public import Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.History
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.DialectBridge.Fifo

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs

open Silmaril.X86.MemoryModel.Tso Silmaril.SSA
open MemoryDialects (sc tso ra)

open RaceLadder (Model)
open Control (Program)

variable {Q : Type} {P : Program V2.X86.x86Interface Nat Q} {q q' : Q}
  {w : World} {es : List Cell} {u : Mem} {b : Model}

theorem runs (h : RaceLadder.Runs b P q q' w.heap (es.map sail) u)
    (ok : ∀ e ∈ es, ready w e) :
    Visible.Runs P.schedule q (es.map sail) q' ∧
      (observations b w).result (es.map ssa) { w with heap := u } := by
  cases b with
  | sc =>
    obtain ⟨ctrl, mem⟩ := (Visible.sc_iff ..).mp h
    exact ⟨ctrl, sc_path mem ok⟩
  | tso =>
    obtain ⟨ctrl, mem⟩ := (Visible.tso_execution_iff _ _ _ (xembed _) _ _ (.inr fun _ => rfl)).mp h
    exact ⟨ctrl, tso_result mem ok⟩
  | ra =>
    obtain ⟨ctrl, _, mem, rfl⟩ := (RA.runs_iff ..).mp h
    exact ⟨ctrl, ra_result mem ok⟩

theorem reflect (ctrl : Visible.Runs P.schedule q (es.map sail) q')
    (h : (observations b w).result (es.map ssa) { w with heap := u }) (no : reflects b es) :
    RaceLadder.Runs b P q q' w.heap (es.map sail) u := by
  cases b with
  | sc => exact (Visible.sc_iff ..).mpr ⟨ctrl, sc_recover h⟩
  | tso =>
    obtain ⟨c, path, empty, eq⟩ := h
    have run := tso_recover path
    rw [drained empty, eq] at run
    exact (Visible.tso_execution_iff _ _ _ (xembed _) _ _ (.inr fun _ => rfl)).mpr ⟨ctrl, run⟩
  | ra => exact (RA.runs_iff ..).mpr ⟨ctrl, ra_recover h (no rfl)⟩

theorem block_iff {start : Nat → BlockBridge.Cursor} {values : Nat → BlockBridge.Val}
    (ok : ∀ e ∈ es, ready w e) (no : reflects b es) :
    ⟨es.map sail, values, u⟩ ∈ BlockModels.base b start w.heap ↔
      BlockBridge.evaluates start (es.map sail) values ∧
        (observations b w).result (es.map ssa) { w with heap := u } := by
  constructor
  · intro h
    have ev := ((BlockModels.base_iff ..).mp h).1
    obtain ⟨_, run, _⟩ := h
    exact ⟨ev, (runs run ok).2⟩
  · rintro ⟨ev, mem⟩
    obtain ⟨d, sched, done⟩ := (BlockBridge.schedule_iff ..).mpr ev
    exact ⟨d, reflect sched mem no, done⟩

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge.Proofs
