module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Defs
public import Silmaril.SSA.PhiView.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Correctness
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms

/-! Exact CF operand readback and selected-transfer agreement for the two header arrivals. -/

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi

open Diamond (Dataflow)
open RVSDG (extend)
open SeaOfNodes.MLIR (sourceInputs)
open Silmaril.MLIR.Arith (Env Var Width)
open Silmaril.MLIR.Pure (Code Operands i1)

variable {Γ Δ carried : List Width} {result : Width}
variable {entrySigs headerSigs : List (List (Diamond.Ty Width))}
variable {g : Program Γ carried result entrySigs headerSigs}

theorem readRows_exists (g : Program Γ carried result entrySigs headerSigs) :
    ∃ rows, readRows g = some rows :=
  Proofs.readRows_exists g

theorem operands_arguments (args : Operands Γ Δ) : operands (arguments args) = args :=
  Proofs.operands_arguments args

/-- A property of the supplied final terminator holds after emitting the producer table. -/
theorem lowerCode_terminal_property {Term : List Width → Type} {args : List (Diamond.Ty Width)}
    {past sigs : List (List (Diamond.Ty Width))} (flow : Dataflow Op args past sigs)
    (scope : MLIR.Lowering.Scope args past Γ)
    (finish : ∀ {δ}, MLIR.Lowering.Scope args (extend past sigs) δ → Term δ)
    (property : ∀ {δ}, Term δ → Prop)
    (valid : ∀ {δ} (s : MLIR.Lowering.Scope args (extend past sigs) δ), property (finish s)) :
    property (terminal (MLIR.Lowering.lowerCode opcode flow scope finish)).2 :=
  Proofs.terminal_property flow scope finish property valid

/-- The emitted body supplies the same environment to either terminator interpretation. -/
theorem eval_terminal {Term : List Width → Type} {α : Type}
    (finish : ∀ {δ}, Term δ → Env δ → α) (code : Code TargetOp Term Γ) (env : Env Γ) :
    code.eval evalOp finish env = finish (terminal code).2 (terminalEnv code env) :=
  Proofs.eval_terminal finish code env

theorem Rows.blockArgs_roundtrip (rows : Rows g) : PhiView.toBlockArgs rows.view = rows.blockArgs :=
  PhiView.toBlockArgs_ofBlockArgs rows.blockArgs

theorem Rows.view_roundtrip (rows : Rows g) : PhiView.ofBlockArgs (PhiView.toBlockArgs rows.view) = rows.view :=
  PhiView.ofBlockArgs_toBlockArgs rows.view

theorem Rows.occurrences_distinct (rows : Rows g) : rows.occurrence .entry ≠ rows.occurrence .backedge :=
  fun equal => Incoming.noConfusion (congrArg PhiView.EdgeOcc.source equal)

/-- Readback recovers the actual CF label and every scoped operand in order. -/
theorem Rows.edge_is_actual (rows : Rows g) (arrival : Incoming) :
    successor arrival (terminal (predecessor g arrival)).2 = some (rows.edge arrival) :=
  Proofs.edge_is_actual rows arrival

/-- The recovered backedge is the true slot. The false slot still targets exit. -/
theorem Rows.latch_terminator (rows : Rows g) :
    ∃ (test : Var (Scope g .backedge) i1) (exit : Operands (Scope g .backedge) [result]),
      (terminal (predecessor g .backedge)).2 = .condBr test (rows.edge .backedge) ⟨.exit, exit⟩ :=
  Proofs.latch_terminator rows

theorem Rows.entry_eval (rows : Rows g) (input : Env Γ) :
    (lower g).entry.eval evalOp (fun term env => term.eval env) input = .inl (rows.frame .entry input) :=
  Proofs.entry_frame rows input

theorem Rows.entry_frame (rows : Rows g) (input : Env Γ) :
    rows.frame .entry input = ⟨.header, bankEnv (g.initial model (sourceInputs input))⟩ :=
  Sum.inl.inj ((rows.entry_eval input).symm.trans (lower_entry_frame g input))

/-- On a taken backedge the recovered column reads the simultaneous native
feedback bank. The CF false slot still exits to the original exit block. -/
theorem Rows.backedge_frame (rows : Rows g) (input : Env Γ) (old next : Values carried)
    (continues : g.step model (sourceInputs input) old = .inr next) :
    rows.frame .backedge ((bankEnv old).append input) = ⟨.header, bankEnv next⟩ :=
  Proofs.backedge_frame rows input old next continues

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi
