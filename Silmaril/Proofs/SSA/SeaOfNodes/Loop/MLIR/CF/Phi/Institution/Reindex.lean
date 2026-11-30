module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Defs
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Execution.Thms
import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Proofs

open CategoryTheory
open CF.Institution (Profile SourceSentence sourceModel)
open Diamond (Dataflow)
open Diamond.Institution (mapDataflow reduct)
open SeaOfNodes.MLIR (Word sourceInputs)
open RVSDG (extend)
open SeaOfNodes.MLIR.Lowering (OpcodeMap Scope lowerCode)
open Silmaril.MLIR.Arith (Env Width)
open Silmaril.MLIR.CF (Cfg Frame Terminator)
open Silmaril.MLIR.Pure (Code Eval Operands OpSignature)

variable {B : Profile} {Op Op' : OpSignature}
variable {P Q : Diamond.Institution.Signature.{0, 0} Width}
variable {Γ Δ : List Width} {ports : List (Diamond.Ty Width)}
variable {past sigs : List (List (Diamond.Ty Width))}
variable {Term Term' : List Width → Type}

private theorem lowerCode_map {f : OpcodeHom Op Op'} {h : P ⟶ Q}
    {emit : OpcodeMap P.op Op} {emit' : OpcodeMap Q.op Op'} (law : @Realizes Op Op' P Q f h emit emit')
    (flow : Dataflow P.op ports past sigs) (scope : Scope ports past Γ)
    (finish : ∀ {δ}, Scope ports (extend past sigs) δ → Term δ) :
    mapCode f (lowerCode emit flow scope finish) = lowerCode emit' (mapDataflow h flow) scope finish := by
  induction flow generalizing Γ with
  | nil => rfl
  | cons op wires rest ih =>
    simp only [lowerCode, mapDataflow, mapCode, law op]
    exact congrArg (Code.letOp _ _) (ih (scope.pushValue _) finish)

private theorem lowerGraph_map {f : OpcodeHom Op Op'} {h : P ⟶ Q}
    {emit : OpcodeMap P.op Op} {emit' : OpcodeMap Q.op Op'} (law : @Realizes Op Op' P Q f h emit emit')
    (g : Loop.Graph P.op (inputSorts B.inputs) [.data B.carried] past sigs (.data B.result)) :
    (lowerGraph emit g).map f = lowerGraph emit' (Loop.Institution.mapGraph h g) := by
  simp only [lowerGraph, Program.map, lowerCode_map law, Loop.Institution.mapGraph]

theorem translateProgram_map {f : OpcodeHom Op Op'} {h : P ⟶ Q}
    {emit : OpcodeMap P.op Op} {emit' : OpcodeMap Q.op Op'} (law : @Realizes Op Op' P Q f h emit emit')
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) :
    (translateProgram emit p oneLatch).map f = translateProgram emit' (p.map h) oneLatch := by
  obtain ⟨carried, entrySigs, headerSigs, graph⟩ := p
  cases oneLatch
  exact lowerGraph_map law graph

theorem translate_map {f : OpcodeHom Op Op'} {h : P ⟶ Q}
    {emit : OpcodeMap P.op Op} {emit' : OpcodeMap Q.op Op'} (law : @Realizes Op Op' P Q f h emit emit')
    (s : SourceSentence B P) : (translate emit s).map f = translate emit' (s.map h) := by
  obtain ⟨s, admitted⟩ := s
  cases s with
  | equation e =>
    obtain ⟨inputs, out, lhs, rhs⟩ := e
    obtain ⟨sameInputs, sameResult, leftLatch, rightLatch⟩ := admitted
    change inputs = inputSorts B.inputs at sameInputs
    change out = .data B.result at sameResult
    subst inputs
    subst out
    change Sentence.equation ((translateProgram emit lhs leftLatch).map f)
      ((translateProgram emit rhs rightLatch).map f) = _
    rw [translateProgram_map law lhs leftLatch, translateProgram_map law rhs rightLatch]
    rfl
  | terminates p =>
    obtain ⟨sameInputs, sameResult, latch⟩ := admitted
    cases sameInputs
    cases sameResult
    exact congrArg Sentence.terminates (translateProgram_map law p latch)

private theorem eval_mapCode {α : Type} (f : OpcodeHom Op Op') (eval : Eval Op')
    (finish : ∀ {δ}, Term δ → Env δ → α) (code : Code Op Term Γ) (env : Env Γ) :
    (mapCode f code).eval eval finish env = code.eval (fun op args => eval (f op) args) finish env := by
  induction code with
  | terminator => rfl
  | letOp op args rest ih => exact ih _

private theorem runFrom_map (f : OpcodeHom Op Op') (p : Program B Op) (eval : Eval Op')
    (input : Env B.inputs) (fuel : Nat) (frame : Frame (Label B.carried B.result)) :
    (p.map f).runFrom eval input fuel frame = p.runFrom (fun op args => eval (f op) args) input fuel frame := by
  induction fuel generalizing frame with
  | zero => rfl
  | succ fuel ih =>
    rcases frame with ⟨label, args⟩
    cases label with
    | exit => rfl
    | header =>
      rw [Program.runFrom, Program.runFrom, ih]
      simp only [Program.headerStep, Program.map, eval_mapCode]

theorem run_map (f : OpcodeHom Op Op') (p : Program B Op) (eval : Eval Op')
    (input : Env B.inputs) (fuel : Nat) :
    (p.map f).run eval input fuel = p.run (fun op args => eval (f op) args) input fuel := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [Program.run, Program.run, runFrom_map]
    simp only [Program.enter, Program.map, eval_mapCode]

private theorem evalColumn_eq (env : Env Γ)
    (col : PhiView.Arguments (Bank.Phi.Types Γ) (Bank.Phi.Types Δ)) :
    Bank.Phi.evalColumn env col = (Bank.Phi.operands col).eval env := by
  induction Δ with
  | nil => rfl
  | cons width rest ih => exact congrArg (Env.cons _) (ih fun i => col i.succ)

private theorem eval_arguments (args : Operands Γ Δ) (env : Env Γ) :
    Bank.Phi.evalColumn env (Bank.Phi.arguments args) = args.eval env := by
  rw [evalColumn_eq, Bank.Phi.operands_arguments]

variable {S : CF.Institution.Signature} {emit : OpcodeMap S.left.op Op} {eval : Eval Op}

private theorem eval_lowerCode {α β : Type} (agrees : Interprets S emit eval)
    (flow : Dataflow S.left.op ports past sigs) (scope : Scope ports past Γ) (env : Env Γ)
    (finish : ∀ {δ}, Scope ports (extend past sigs) δ → Term δ)
    (finish' : ∀ {δ}, Scope ports (extend past sigs) δ → Term' δ)
    (observe : ∀ {δ}, Term δ → Env δ → α) (observe' : ∀ {δ}, Term' δ → Env δ → β)
    (wrap : α → β)
    (same : ∀ {δ} (s : Scope ports (extend past sigs) δ) (vals : Env δ),
      wrap (observe (finish s) vals) = observe' (finish' s) vals) :
    wrap ((lowerCode emit flow scope finish).eval eval observe env) =
      (lowerCode opcode (mapDataflow S.hom flow) scope finish').eval evalOp observe' env := by
  induction flow generalizing Γ with
  | nil => exact same scope env
  | cons op wires rest ih =>
    simp only [lowerCode, mapDataflow, Code.eval, agrees op]
    exact ih (scope.pushValue _) _ finish finish' same

variable (g : Loop.Graph S.left.op (inputSorts B.inputs) [.data B.carried] past sigs (.data B.result))

private theorem entry_eq (agrees : Interprets S emit eval) (input : Env B.inputs) :
    Sum.inl ((lowerGraph emit g).enter eval input) =
      (CF.lower (Loop.Institution.mapGraph S.hom g)).entry.eval evalOp (fun term env => term.eval env) input := by
  simp only [Program.enter, lowerGraph, CF.lower, CF.Bank.lower, Loop.Institution.mapGraph]
  apply eval_lowerCode agrees g.preheader
  intro _ scope env
  simp only [CF.Bank.entryTerm, Terminator.eval, eval_arguments]
  rfl

private theorem header_eq (agrees : Interprets S emit eval) (input : Env B.inputs) (old : Env [B.carried]) :
    Sum.inl ((lowerGraph emit g).headerStep eval input old) =
      ((CF.lower (Loop.Institution.mapGraph S.hom g)).block .header).eval evalOp
        (fun term env => term.eval env) (old.append input) := by
  simp only [Program.headerStep, lowerGraph, CF.lower, CF.Bank.lower, Loop.Institution.mapGraph]
  apply eval_lowerCode agrees g.header
  intro _ scope env
  simp only [CF.Bank.headerTerm, Terminator.eval, eval_arguments]
  split <;> rfl

private theorem runFrom_eq (agrees : Interprets S emit eval) (input : Env B.inputs) (fuel : Nat)
    (frame : Frame (Label B.carried B.result)) :
    (lowerGraph emit g).runFrom eval input fuel frame =
      (CF.lower (Loop.Institution.mapGraph S.hom g)).runFrom evalOp fuel input frame := by
  induction fuel generalizing frame with
  | zero => rfl
  | succ fuel ih =>
    rcases frame with ⟨label, args⟩
    cases label with
    | exit => cases args with | cons value tail => cases tail; rfl
    | header =>
      rw [Program.runFrom, ih]
      change (CF.lower (Loop.Institution.mapGraph S.hom g)).runFrom evalOp fuel input _ =
        (CF.lower (Loop.Institution.mapGraph S.hom g)).runBlock evalOp input (fuel + 1)
          ((CF.lower (Loop.Institution.mapGraph S.hom g)).block .header) (args.append input)
      rw [Cfg.runBlock, ← header_eq g agrees]
      rfl

private theorem run_eq (agrees : Interprets S emit eval) (input : Env B.inputs) (fuel : Nat) :
    (lowerGraph emit g).run eval input fuel =
      (CF.lower (Loop.Institution.mapGraph S.hom g)).run evalOp fuel input := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [Program.run, runFrom_eq g agrees, Cfg.run, Cfg.runBlock, ← entry_eq g agrees]
    rfl

theorem translateProgram_run_eq (agrees : Interprets S emit eval)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (fuel : Nat) :
    (translateProgram emit p oneLatch).run eval input fuel =
      (Institution.translateProgram S p oneLatch).rows.run input fuel := by
  obtain ⟨carried, entrySigs, headerSigs, graph⟩ := p
  cases oneLatch
  exact (run_eq graph agrees input fuel).trans
    ((Institution.translateProgram S ⟨_, _, _, graph⟩ rfl).rows.run_eq input fuel).symm

variable {T : CF.Institution.Signature} {f : OpcodeHom Op Op'} {h : P ⟶ T.left}
variable {emit₀ : OpcodeMap P.op Op} {emit₁ : OpcodeMap T.left.op Op'} {eval₁ : Eval Op'}

private theorem returns_eq (agrees : Interprets S emit eval)
    (p : Loop.Institution.Program S.left (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    (translateProgram emit p oneLatch).Returns eval input value ↔
      (Institution.translateProgram S p oneLatch).Returns input value :=
  exists_congr fun fuel => by rw [translateProgram_run_eq agrees p oneLatch input fuel]

theorem translateProgram_returns_reduct (law : @Realizes Op Op' P T.left f h emit₀ emit₁) (agrees : Interprets T emit₁ eval₁)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) (input : Env B.inputs) (value : Word B.result) :
    ((translateProgram emit₀ p oneLatch).map f).Returns eval₁ input value ↔
      p.graph.Returns (reduct h (sourceModel T)) (sourceInputs input) value := by
  rw [translateProgram_map law p oneLatch]
  exact (returns_eq agrees (p.map h) oneLatch input value).trans
    (Institution.translateProgram_returns_reduct h p oneLatch input value)

private theorem holds_eq (agrees : Interprets S emit eval) (s : SourceSentence B S.left) :
    (translate emit s).Holds eval ↔ (Institution.translate S s).Holds := by
  obtain ⟨s, admitted⟩ := s
  cases s with
  | equation e =>
    obtain ⟨inputs, out, lhs, rhs⟩ := e
    obtain ⟨sameInputs, sameResult, leftLatch, rightLatch⟩ := admitted
    change inputs = inputSorts B.inputs at sameInputs
    change out = .data B.result at sameResult
    subst inputs
    subst out
    exact forall_congr' fun input => forall_congr' fun value =>
      iff_congr (returns_eq agrees lhs leftLatch input value) (returns_eq agrees rhs rightLatch input value)
  | terminates p =>
    obtain ⟨sameInputs, sameResult, latch⟩ := admitted
    cases sameInputs
    cases sameResult
    exact forall_congr' fun input => exists_congr fun value => returns_eq agrees p latch input value

theorem satisfaction_reduct (law : @Realizes Op Op' P T.left f h emit₀ emit₁) (agrees : Interprets T emit₁ eval₁)
    (s : SourceSentence B P) :
    ((translate emit₀ s).map f).Holds eval₁ ↔ s.val.Holds (reduct h (sourceModel T)) := by
  rw [translate_map law s]
  exact (holds_eq agrees (s.map h)).trans (Institution.satisfaction_reduct h s)

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex.Proofs
