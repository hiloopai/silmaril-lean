module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Spec
public import Silmaril.Wasm.Logic.Total.Defs

/-! # Every-run specifications of the step function and its wrappers -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

open Core Logic.Hoare
open Logic.Core (Outcome)

variable {H : Type}

/-- Relate a function exit to a Core result. A normal exit carries exactly one i32. -/
def onResult (R : Result → Prop) : Outcome → Prop
  | .normal vs => ∃ x, vs = [.i32 x] ∧ R (status x)
  | .trap => R .trap
  | .throw a => R (.throw a)
  | _ => False

/-- The module resolves the step index to an address present whenever a call is due. -/
structure StepBinding (ready : Store H → Prop) (mod : ModuleInst) (step : FuncIdx)
    (addr : Nat) : Prop where
  index : mod.funcs[step.toNat]? = some addr
  present : ∀ s, ready s → ∃ fi, s.funcs[addr]? = some fi

/-- Only a zero reply needs to re-establish readiness for another call. -/
def stepSpec (ready : Store H → Prop) (call : Store H → Store H → Result → Prop) : FSpec H where
  pre s args := ready s ∧ args = []
  post s _ t := onResult fun r => call s t r ∧ (r = status 0 → ready t)

/-- The store and result come from a finite execution of the supplied call relation. -/
def runnerPost (call : Store H → Store H → Result → Prop) (fuel : Option Nat)
    (s t : Store H) : Outcome → Prop :=
  onResult (fun r => ∃ k, Executes call fuel k s t r)

/-- The wrapper itself must be installed on entry. Its address is never fetched again. -/
def runSpec (ready : Store H → Prop) (call : Store H → Store H → Result → Prop)
    (addr : Nat) (fi : FuncInst H) : FSpec H where
  pre s args := s.funcs[addr]? = some fi ∧ ready s ∧ ∃ x, args = [.i32 x]
  post s args t o := ∃ x, args = [.i32 x] ∧ runnerPost call (some x.toNat) s t o

def driveSpec (ready : Store H → Prop) (call : Store H → Store H → Result → Prop)
    (addr : Nat) (fi : FuncInst H) : FSpec H where
  pre s args := s.funcs[addr]? = some fi ∧ ready s ∧ args = []
  post s _ t := runnerPost call none s t

end Silmaril.Wasm.Execution.ForthEngine.Run
