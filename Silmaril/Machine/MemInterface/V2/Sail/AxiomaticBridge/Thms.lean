module

public import Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AxiomaticBridge.Execution
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.AxiomaticBridge.Blocks

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge

open Silmaril.X86.MemoryModel
open Tso Axiomatic BlockBridge

variable {es : Word} {p : List Word} {m u : Mem} {Q : Type}
    {P : Control.Program V2.X86.x86Interface Nat Q} {a b : Q}

/-- Every finite word has a table of per-thread observations. -/
theorem projects_lanes (es : Word) : Projects es (lanes es) := Proofs.projects_lanes es

/-- Expand weak steps to instruction and propagation transitions in OpAx. -/
theorem run_of_execution (h : Execution XWeakStep (xembed m) es (xembed u))
    (proj : Projects es p) : OpAx.Run p m (xembed u) :=
  Proofs.run_of_execution h proj

/-- Recover an interleaving, allowing internal propagation after the last instruction. -/
theorem extract_run (ht : OpAx.ThreadsOk p) (h : OpAx.Run p m (xembed u)) :
    ∃ es s, Projects es p ∧ Execution XWeakStep (xembed m) es s ∧ XFlushes s (xembed u) :=
  Proofs.extract_run ht h

/-- Use any Sail control graph. Same-thread overlapping cells must coincide. -/
theorem tso_candidate (h : Visible.Runs (P.run Control.tso XFlush) (a, xembed m) es (b, xembed u))
    (proj : Projects es p) (hc : OpAx.ThreadCells p) :
    ∃ x, OpAx.Explains Exec.Tso p m (xembed u) x ∧ OpAx.RmwPaired x := by
  have run := ((Visible.tso_execution_iff _ _ _ _ _ _ (.inr fun _ => rfl)).mp h).2
  exact OpAx.run_explains_tso_paired (Proofs.threadsOk proj) hc (run_of_execution run proj)

/-- The same candidate explains the reads and final heap in the existing
axiomatic RA and plain catch-fire models. -/
theorem lattice_candidate (h : Visible.Runs (P.run Control.tso XFlush) (a, xembed m) es (b, xembed u))
    (proj : Projects es p) (hc : OpAx.ThreadCells p) :
    ∃ x, OpAx.Explains Exec.Tso p m (xembed u) x ∧ OpAx.RmwPaired x ∧
      OpAx.Explains Exec.Ra p m (xembed u) x ∧ OpAx.Explains Lattice.cfPlain p m (xembed u) x := by
  obtain ⟨x, hx, hp⟩ := tso_candidate h proj hc
  exact ⟨x, hx, hp, hx.mono Lattice.tso_le_ra, hx.mono Lattice.tso_le_cfPlain⟩

/-- SC has an immediate-flush realization and therefore a TSO candidate. -/
theorem sc_to_tso_candidate (h : Visible.Runs (P.run Control.sc Control.noEnv) (a, m) es (b, u))
    (proj : Projects es p) (hc : OpAx.ThreadCells p) :
    ∃ x, OpAx.Explains Exec.Tso p m (xembed u) x ∧ OpAx.RmwPaired x :=
  tso_candidate (Visible.of_sc h) proj hc

/-- The block primitive signatures imply all three structural hypotheses. -/
theorem block_shape {q : Nat → Cursor} {v : Nat → Val} (h : localEval q p v) :
    OpAx.ThreadsOk p ∧ OpAx.ThreadCells p ∧ OpAx.RmwSized p :=
  Proofs.block_shape h

/-- On covered bytes, the axiomatic and Sail TSO models of the same
LambdaSSA blocks have exactly the same completing, drained observations. -/
theorem blocks_iff (q : Nat → Cursor) (v : Nat → Val) (p : List Word)
    (m u : Mem) (covered : OpAx.InitCovers p m) :
    (∃ es q', Projects es p ∧ Visible.Runs (program.run Control.tso XFlush)
      (q, xembed m) es (q', xembed u) ∧ finished q' v) ↔
    localEval q p v ∧ ∃ x, OpAx.Explains Exec.Tso p m (xembed u) x ∧ OpAx.RmwPaired x :=
  Proofs.blocks_iff q v p m u covered

/-- The existing axiomatic store-buffering example runs on real Sail
blocks with both loads yielding zero. No SC candidate explains it. -/
theorem sb_separates :
    ∃ es u q', Projects es OpAx.sbP ∧ Visible.Runs (program.run Control.tso XFlush)
      (sb, xembed Tso.Litmus.zeroMem) es (q', xembed u) ∧
      finished q' (fun _ => SB.zeros false) ∧
      ∀ x, ¬ OpAx.Explains Exec.Sc OpAx.sbP Tso.Litmus.zeroMem (xembed u) x :=
  Proofs.sb_separates

end Silmaril.Machine.MemInterface.V2.Sail.AxiomaticBridge
