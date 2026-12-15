module

public import Silmaril.Wasm.Execution.ForthEngine.Run.Defs
public import Silmaril.Wasm.Execution.Core.Runtime

/-! # Observable calls made by the two runners -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run

def status (x : BitVec 32) : Core.Result := .values [.i32 x]

/-- All nonzero bit patterns stop the loop, including negative engine
statuses. Traps and throws escape without conversion to a status. -/
inductive Stops : Core.Result → Prop
  | code {x : BitVec 32} : x ≠ 0 → Stops (status x)
  | trap : Stops .trap
  | throw (a : Nat) : Stops (.throw a)

/-- An independent call-counted run. `none` permits unlimited calls.
`some n` budgets completed calls to step, including the last one. -/
inductive Executes {S : Type} (call : S → S → Core.Result → Prop) :
    Option Nat → Nat → S → S → Core.Result → Prop
  | pause {s} : Executes call (some 0) 0 s s (status 0)
  | stop {fuel : Option Nat} {s t r} : call s t r → Stops r → Executes call (fuel.map Nat.succ) 1 s t r
  | more {fuel k s t u r} : call s t (status 0) → Executes call fuel k t u r →
      Executes call (fuel.map Nat.succ) (k + 1) s u r

end Silmaril.Wasm.Execution.ForthEngine.Run
