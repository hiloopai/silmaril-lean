module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Reduction.Defs
public import Silmaril.Wasm.Execution.Core.Entry.Defs

/-! # The nullary step function at a fixed address in the current store -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

open Core Numerics Validation

variable {H : Type} (P : Profile) (host : HostSemantics H)

/-- The actual finite outcomes of invoking step, with its complete output store. -/
def Invoked (addr : Nat) (s t : Store H) (r : Result) : Prop :=
  Entry.Finishes P host (invoke s addr []) ⟨t, {}, r.toAdmin⟩ r

/-- Each ready store still contains a nullary step function returning i32.
Only a continuing reply must restore readiness. Calls may also diverge or block. -/
structure StepOK (mi : ModuleInst) (idx : FuncIdx) (addr : Nat) (ready : Store H → Prop) : Prop where
  index : mi.funcs[idx.toNat]? = some addr
  bound : ∀ s, ready s → ∃ fi, s.funcs[addr]? = some fi ∧ Expand fi.type (.func .nil (.cons .i32 .nil))
  result : ∀ {s t r}, ready s → Invoked P host addr s t r →
    Stops r ∨ (r = status 0 ∧ ready t)

/-- Exactly `k` zero replies reach a store where the next step has an
infinite Core execution. Other step outcomes may still be possible. -/
def ReachesDivergentCall (addr k : Nat) (s : Store H) : Prop :=
  ∃ t, Executes (Invoked P host addr) (some k) k s t (status 0) ∧ Diverges P host (invoke t addr [])

end Silmaril.Wasm.Execution.ForthEngine.Run
