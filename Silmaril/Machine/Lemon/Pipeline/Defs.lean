module

public import Silmaril.Semantics.Tokens.Driver.Operations.Defs

/-! The shared call contract of an external explicit-EOF client. -/

@[expose] public section
namespace Silmaril.Machine.Lemon.Pipeline

open Silmaril.Tokens.Driver
open Silmaril.Semantics.FunctionBag

structure Model (α L T E F R C P SO PO : Type) where
  lexer : Tokenizer α L T E
  input : List α
  port : Port C T
  source : Cursor L → C → Prop
  parser : P → C → Prop
  reads : SourceObserves L T E R SO
  parse : Push P T F R PO

variable {α L T E F R C P SO PO Call : Type}

def Model.admits (model : Model α L T E F R C P SO PO) : Request T → C → Prop
  | .next, before => model.port.ready before
  | .push token, before => model.port.offered token before

def Model.post (model : Model α L T E F R C P SO PO) :
    Operations.Returns (signature T E F R) C (observation SO PO)
  | .next, before, reply, after, events =>
    model.port.afterPull reply after ∧
    (∀ l, model.source l before → ∃ l', model.lexer.Allows model.input l reply l' ∧
      model.reads l reply l' events ∧ model.source l' after) ∧
    (∀ p, model.parser p before → model.parser p after)
  | .push token, before, reply, after, events =>
    model.port.ready after ∧
    (∀ p, model.parser p before → ∃ p', model.parse token p reply p' events ∧ model.parser p' after) ∧
    (∀ l, model.source l before → model.source l after)

def Model.contract (model : Model α L T E F R C P SO PO) :
    Operations.Contract (signature T E F R) C (observation SO PO) :=
  ⟨model.admits, model.post⟩

/-- View the same protocol in a different concrete state space. -/
def Model.comap {N : Type} (model : Model α L T E F R C P SO PO) (state : N → C) :
    Model α L T E F R N P SO PO where
  lexer := model.lexer
  input := model.input
  port := ⟨model.port.ready ∘ state, fun token => model.port.offered token ∘ state,
    model.port.exclusive, model.port.unique⟩
  source := fun l => model.source l ∘ state
  parser := fun p => model.parser p ∘ state
  reads := model.reads
  parse := model.parse

/-- Totality and refinement of the client as a sequence of calls. The client
handles each terminal reply using the explicit-EOF policy of `Runs`. -/
structure Model.Client (model : Model α L T E F R C P SO PO)
    (runner : BagRunner C T E F R SO PO Call) : Prop where
  progress : ∀ {before l p}, model.source l before → model.parser p before →
    model.port.ready before → ∃ trace result after,
      Runs (model.port.admitNext runner.next) (model.port.admitPush runner.push) before trace result after
  returns : ∀ {before trace result after l p}, model.source l before → model.parser p before →
    model.port.ready before → Runs runner.next runner.push before trace result after →
    ∃ l' p', Runs (model.port.admitNext runner.next) (model.port.admitPush runner.push)
        before trace result after ∧
      Runs (model.lexer.liftNext model.input model.reads) (liftPush model.parse)
        (l, p) trace result (l', p') ∧ model.source l' after ∧ model.parser p' after ∧ model.port.ready after

end Silmaril.Machine.Lemon.Pipeline
