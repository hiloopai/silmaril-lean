module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Defs
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi.Proofs

open Diamond (Dataflow)
open RVSDG (extend)
open SeaOfNodes.MLIR.Lowering (lowerCode)
open Silmaril.MLIR.Arith (Env Var Width)
open Silmaril.MLIR.CF (Edge Frame Terminator)
open Silmaril.MLIR.Pure (Code Operands i1)

variable {Γ Δ carried : List Width} {result : Width}
variable {entrySigs headerSigs : List (List (Diamond.Ty Width))}
variable {g : Program Γ carried result entrySigs headerSigs}

set_option backward.isDefEq.respectTransparency false

private theorem terminal_property {Term : List Width → Type} {args : List (Diamond.Ty Width)}
    {past sigs : List (List (Diamond.Ty Width))} (flow : Dataflow Op args past sigs)
    (scope : MLIR.Lowering.Scope args past Γ)
    (finish : ∀ {δ}, MLIR.Lowering.Scope args (extend past sigs) δ → Term δ)
    (property : ∀ {δ}, Term δ → Prop)
    (valid : ∀ {δ} (s : MLIR.Lowering.Scope args (extend past sigs) δ), property (finish s)) :
    property (terminal (lowerCode opcode flow scope finish)).2 := by
  induction flow generalizing Γ with
  | nil => exact valid scope
  | cons op wires rest ih => exact ih (scope.pushValue _) finish valid

private theorem entry_shape (g : Program Γ carried result entrySigs headerSigs) :
    ∃ args : Operands (Phi.Scope g .entry) carried,
      (terminal (predecessor g .entry)).2 = .br ⟨.header, args⟩ :=
  terminal_property g.preheader (entryScope Γ) (entryTerm g)
    (fun term => ∃ args, term = .br ⟨.header, args⟩) (fun _ => ⟨_, rfl⟩)

private theorem latch_shape (g : Program Γ carried result entrySigs headerSigs) :
    ∃ (test : Var (Phi.Scope g .backedge) i1) (args : Operands (Phi.Scope g .backedge) carried)
      (exit : Operands (Phi.Scope g .backedge) [result]),
      (terminal (predecessor g .backedge)).2 = .condBr test ⟨.header, args⟩ ⟨.exit, exit⟩ :=
  terminal_property g.header (headerScope Γ carried) (headerTerm g)
    (fun term => ∃ test args exit, term = .condBr test ⟨.header, args⟩ ⟨.exit, exit⟩)
    (fun _ => ⟨_, _, _, rfl⟩)

theorem readRows_exists (g : Program Γ carried result entrySigs headerSigs) :
    ∃ rows, readRows g = some rows := by
  obtain ⟨entry, entryEq⟩ := entry_shape g
  obtain ⟨test, latch, exit, latchEq⟩ := latch_shape g
  have entryPresent : (incoming g .entry).isSome = true := by
    simp only [incoming, entryEq]; rfl
  have latchPresent : (incoming g .backedge).isSome = true := by
    simp only [incoming, latchEq]; rfl
  simp only [readRows, entryPresent, latchPresent, and_self, dite_true]
  exact ⟨_, rfl⟩

private theorem variableAt_operand {w : Width} (v : Var Γ w) :
    variableAt (operand v).val (operand v).property = v := by
  induction v with
  | here => rfl
  | there v ih =>
    change Var.there (variableAt (operand v).val (operand v).property) = .there v
    rw [ih]

theorem operands_arguments (args : Operands Γ Δ) : operands (arguments args) = args := by
  induction args with
  | nil => rfl
  | cons v rest ih =>
    change Operands.cons (variableAt (operand v).val (operand v).property) (operands (arguments rest)) = .cons v rest
    rw [variableAt_operand, ih]

private theorem recovered (rows : Rows g) (arrival : Incoming) :
    rows.edge arrival = ⟨.header, rows.operands arrival⟩ := by
  change (⟨.header, operands (arguments (rows.operands arrival))⟩ : Edge (Label carried result) _) = _
  rw [operands_arguments]

theorem edge_is_actual (rows : Rows g) (arrival : Incoming) :
    successor arrival (terminal (predecessor g arrival)).2 = some (rows.edge arrival) := by
  rw [recovered]
  have checked := rows.checked arrival
  unfold incoming at checked
  cases picked : successor arrival (terminal (predecessor g arrival)).2 with
  | none => simp [picked] at checked
  | some edge =>
    rw [picked] at checked
    rcases edge with ⟨label, args⟩
    cases label with
    | exit => cases checked
    | header =>
      cases Option.some.inj (show some args = some (rows.operands arrival) from checked)
      rfl

theorem latch_terminator (rows : Rows g) :
    ∃ (test : Var (Phi.Scope g .backedge) i1) (exit : Operands (Phi.Scope g .backedge) [result]),
      (terminal (predecessor g .backedge)).2 = .condBr test (rows.edge .backedge) ⟨.exit, exit⟩ := by
  obtain ⟨test, args, exit, shape⟩ := latch_shape g
  have actual := edge_is_actual rows .backedge
  rw [shape] at actual
  have equal : (⟨.header, args⟩ : Edge (Label carried result) _) = rows.edge .backedge := Option.some.inj actual
  exact ⟨test, exit, shape.trans (congrArg
    (fun edge => (Terminator.condBr test edge ⟨.exit, exit⟩ : Terminator (Label carried result) [result] _)) equal)⟩

private theorem eval_terminal {Term : List Width → Type} {α : Type}
    (finish : ∀ {δ}, Term δ → Env δ → α) (code : Code TargetOp Term Γ) (env : Env Γ) :
    code.eval evalOp finish env = finish (terminal code).2 (terminalEnv code env) := by
  induction code with
  | terminator => rfl
  | letOp _ _ _ ih => exact ih _

theorem entry_frame (rows : Rows g) (input : Env Γ) :
    (lower g).entry.eval evalOp (fun term env => term.eval env) input = .inl (rows.frame .entry input) := by
  change (predecessor g .entry).eval evalOp (fun term env => term.eval env) input = _
  rw [eval_terminal]
  obtain ⟨args, shape⟩ := entry_shape g
  have actual := edge_is_actual rows .entry
  rw [shape] at actual ⊢
  have equal : (⟨.header, args⟩ : Edge (Label carried result) _) = rows.edge .entry := Option.some.inj actual
  rw [Rows.frame, ← equal]
  rfl

theorem backedge_frame (rows : Rows g) (input : Env Γ) (old next : Values carried)
    (continues : g.step model (SeaOfNodes.MLIR.sourceInputs input) old = .inr next) :
    rows.frame .backedge ((bankEnv old).append input) = ⟨.header, bankEnv next⟩ := by
  have ran := lower_header_frame g input old
  rw [continues] at ran
  let env := (bankEnv old).append input
  change (predecessor g .backedge).eval evalOp (fun term vals => term.eval vals) env = _ at ran
  rw [eval_terminal] at ran
  obtain ⟨test, exit, shape⟩ := latch_terminator rows
  rw [shape] at ran
  change Sum.inl (if _ then (rows.edge .backedge).eval _
    else (⟨.exit, exit⟩ : Edge (Label carried result) _).eval _) = _ at ran
  split at ran
  · exact Sum.inl.inj ran
  · have targets := congrArg (fun frame : Frame (Label carried result) =>
      match frame.label with | .header => true | .exit => false) (Sum.inl.inj ran)
    cases targets

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Bank.Phi.Proofs
