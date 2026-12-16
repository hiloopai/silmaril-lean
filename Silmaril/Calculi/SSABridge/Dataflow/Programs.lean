module

public import Silmaril.Calculi.SSABridge.Dataflow.Syntax

/-!
# Dispatch and feedback over correlated expressions

A selector receives the state and supplies a fresh argument to either arm.
The loop sends the chosen arm's result to a separate instruction that
decides whether to return or supply the next state.
-/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Dataflow

open Isotope

/-- The context selects one of three interfaces. An arm has the new
payload at index zero and the previous state at index one. -/
inductive Program (P E : Type) : SSA.Ctx (sig P E) → Type
  | expr (a : Plan P E) : Program P E Γ
  | branch (l r : Plan P E) : Program P E [A]
  | loop (l r : Plan P E) : Program P E []
  deriving DecidableEq

namespace Program

variable {P E : Type} {Δ : SSA.Ctx (sig P E)}

def normal : Program P E Δ → Program P E Δ
  | .expr a => .expr a.normal
  | .branch l r => .branch l.normal r.normal
  | .loop l r => .loop l.normal r.normal

def admitted : Program P E Δ → Bool
  | .expr a => a.admitted
  | .branch l r | .loop l r => l.admitted && r.admitted

def serial : Program P E Δ → Program P E Δ
  | .expr a => .expr a.serial
  | .branch l r => .branch l.serial r.serial
  | .loop l r => .loop l.serial r.serial

def dispatch (l r : Plan P E) : SSA.Tm (sig P E) .imp [A] A :=
  .case (.eop (S := sig P E) .select (.var .z)) l.source r.source

def source : Program P E Δ → SSA.Tm (sig P E) .imp Δ A
  | .expr a => a.source
  | .branch l r => dispatch l r
  | .loop l r => .iter (.eop (S := sig P E) .start .unit) (.eop (S := sig P E) .step (dispatch l r))

/-- LetCase covers the two open interfaces. -/
def caseCode : Program P E (A :: Δ) → LetCase.LocallyNameless.Tm Empty (Op (sig P E)) (A :: Δ).length
  | .expr a => a.caseCode
  | .branch l r => .case (.op (.imp .select) (.bv 0)) l.caseCode r.caseCode

def parDispatch (l r : Plan P E) : LetParIter.Tm Empty (Op (sig P E)) 1 :=
  .case LetParIter.hasCase (.op (.imp .select) (.bv 0)) l.parCode r.parCode

def parCode : Program P E Δ → LetParIter.Tm Empty (Op (sig P E)) Δ.length
  | .expr a => a.parCode
  | .branch l r => parDispatch l r
  | .loop l r => .iter rfl (.op (.imp .start) .unit) (.op (.imp .step) (parDispatch l r))

def dispatchTyping (l r : Plan P E) :
    Parallel.Derivation (Op (sig P E)) .nil (.snoc .nil B) (parDispatch l r) B :=
  .case (.op .bv) l.typing r.typing

def typing : (x : Program P E Δ) →
    Parallel.Derivation (Op (sig P E)) .nil (context Δ) x.parCode B
  | .expr a => a.typing
  | .branch l r => dispatchTyping l r
  | .loop l r => .iter (.op .unit) (.op (dispatchTyping l r))

end Program
end Silmaril.Calculi.SSABridge.Dataflow
