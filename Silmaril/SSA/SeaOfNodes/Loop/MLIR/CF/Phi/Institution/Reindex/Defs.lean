module

public import Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Defs

/-! Typed explicit Φ programs whose producer opcode signature can vary. -/

@[expose] public section

namespace Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex

open CategoryTheory
open CF.Institution (Profile SourceSentence)
open SeaOfNodes.MLIR (Word)
open SeaOfNodes.MLIR.Lowering (OpcodeMap lowerCode valueWidth)
open Silmaril.MLIR.Arith (Env Var Width)
open Silmaril.MLIR.CF (Frame)
open Silmaril.MLIR.Pure (Code Eval Operands OpSignature i1)
open Bank.Phi (Types arguments evalColumn)

abbrev OpcodeHom (Op Op' : OpSignature) := ∀ {ins out}, Op ins out → Op' ins out

/-- Relabel the typed bindings, retaining the operands and final scoped payload. -/
def mapCode {Op Op' : OpSignature} {Term : List Width → Type} (f : OpcodeHom Op Op') :
    {Γ : List Width} → Code Op Term Γ → Code Op' Term Γ
  | _, .terminator t => .terminator t
  | _, .letOp op args rest => .letOp (f op) args (mapCode f rest)

abbrev Column (Γ : List Width) (w : Width) := PhiView.Arguments (Types Γ) (Types [w])

/-- At the header's true slot, read the backedge Φ column in the predecessor
scope. The false slot passes the original exit operand tuple. -/
structure Latch (B : Profile) (Γ : List Width) where
  test : Var Γ i1
  feedback : Column Γ B.carried
  exit : Operands Γ [B.result]

/-- The preheader and true slot each carry one checked Φ column in their own
scope. The distinct exit block returns its singleton argument. -/
structure Program (B : Profile) (Op : OpSignature) where
  entry : Code Op (fun Γ => Column Γ B.carried) B.inputs
  header : Code Op (Latch B) (B.carried :: B.inputs)

variable {B : Profile} {Op Op' : OpSignature}

/-- This operation traverses the target code and keeps its already typed Φ columns. -/
def Program.map (f : OpcodeHom Op Op') (p : Program B Op) : Program B Op' :=
  ⟨mapCode f p.entry, mapCode f p.header⟩

def Program.enter (p : Program B Op) (eval : Eval Op) (input : Env B.inputs) : Frame (Label B.carried B.result) :=
  p.entry.eval eval (fun col env => ⟨.header, evalColumn env col⟩) input

def Program.headerStep (p : Program B Op) (eval : Eval Op) (input : Env B.inputs)
    (old : Env [B.carried]) : Frame (Label B.carried B.result) :=
  p.header.eval eval (fun latch env =>
    if (env.get latch.test).getLsbD 0 then ⟨.header, evalColumn env latch.feedback⟩
    else ⟨.exit, latch.exit.eval env⟩) (old.append input)

def Program.runFrom (p : Program B Op) (eval : Eval Op) (input : Env B.inputs) :
    Nat → Frame (Label B.carried B.result) → Option (Env [B.result])
  | 0, _ => none
  | fuel + 1, ⟨.header, old⟩ => p.runFrom eval input fuel (p.headerStep eval input old)
  | _ + 1, ⟨.exit, out⟩ => some out

/-- Execute the Φ columns with one fuel unit per emitted CF block. -/
def Program.run (p : Program B Op) (eval : Eval Op) (input : Env B.inputs) :
    Nat → Option (Env [B.result])
  | 0 => none
  | fuel + 1 => p.runFrom eval input fuel (p.enter eval input)

def Program.Returns (p : Program B Op) (eval : Eval Op) (input : Env B.inputs) (value : Word B.result) : Prop :=
  ∃ fuel, p.run eval input fuel = some (.cons value .nil)

inductive Sentence (B : Profile) (Op : OpSignature) where
  | equation (lhs rhs : Program B Op)
  | terminates (p : Program B Op)

def Sentence.map (f : OpcodeHom Op Op') : Sentence B Op → Sentence B Op'
  | .equation lhs rhs => .equation (lhs.map f) (rhs.map f)
  | .terminates p => .terminates (p.map f)

def Sentence.Holds (eval : Eval Op) : Sentence B Op → Prop
  | .equation lhs rhs => ∀ input value, lhs.Returns eval input value ↔ rhs.Returns eval input value
  | .terminates p => ∀ input, ∃ value, p.Returns eval input value

variable {P : Diamond.Institution.Signature.{0, 0} Width}

/-- Emit typed producer bindings and read each of the lowering's two incoming
operand tuples as the Φ column at that occurrence. -/
def lowerGraph (emit : OpcodeMap P.op Op) {entrySigs headerSigs : List (List (Diamond.Ty Width))}
    (g : Loop.Graph P.op (inputSorts B.inputs) [.data B.carried] entrySigs headerSigs (.data B.result)) :
    Program B Op where
  entry := lowerCode emit g.preheader (entryScope B.inputs)
    (fun scope => arguments (Bank.bankOperands scope (g.phiInputs .entry)))
  header := lowerCode emit g.header (headerScope B.inputs B.carried)
    (fun scope => ⟨scope.resolveValue g.predicate,
      arguments (Bank.bankOperands scope (g.phiInputs .backedge)), .cons (scope.resolveValue g.result) .nil⟩)

def translateProgram (emit : OpcodeMap P.op Op)
    (p : Loop.Institution.Program P (inputSorts B.inputs) (.data B.result))
    (oneLatch : p.carried = [.data B.carried]) : Program B Op := by
  obtain ⟨carried, entrySigs, headerSigs, graph⟩ := p
  cases oneLatch
  exact lowerGraph emit graph

def translate (emit : OpcodeMap P.op Op) (s : SourceSentence B P) : Sentence B Op := by
  obtain ⟨s, admitted⟩ := s
  cases s with
  | equation e =>
    obtain ⟨inputs, out, lhs, rhs⟩ := e
    obtain ⟨sameInputs, sameResult, leftLatch, rightLatch⟩ := admitted
    change inputs = inputSorts B.inputs at sameInputs
    change out = .data B.result at sameResult
    subst inputs
    subst out
    exact .equation (translateProgram emit lhs leftLatch) (translateProgram emit rhs rightLatch)
  | terminates p =>
    obtain ⟨sameInputs, sameResult, latch⟩ := admitted
    cases sameInputs
    cases sameResult
    exact .terminates (translateProgram emit p latch)

variable {Q : Diamond.Institution.Signature.{0, 0} Width}

/-- The target relabelling realizes the source opcode map at each typed profile. -/
def Realizes (f : OpcodeHom Op Op') (h : P ⟶ Q)
    (emit : OpcodeMap P.op Op) (emit' : OpcodeMap Q.op Op') : Prop :=
  ∀ {ins out} (op : P.op ins out), f (emit op) = emit' (h.opcode op)

/-- An evaluator implements the concrete interpretation on the emitted primitives. -/
def Interprets (S : CF.Institution.Signature) (emit : OpcodeMap S.left.op Op) (eval : Eval Op) : Prop :=
  ∀ {ins out} (op : S.left.op ins out) (args : Env (ins.map valueWidth)),
    eval (emit op) args = evalOp (opcode (S.hom.opcode op)) args

end Silmaril.SSA.SeaOfNodes.Loop.MLIR.CF.Phi.Institution.Reindex
