module

public import Silmaril.Languages.Python.Symbolic.Response.Defs
public import Mathlib.Logic.Encodable.Basic

/-! Constructive finite prefixes for the bounded response judgment.
Only the incoming value is encoded. The active loop and exact residual frame
are recovered from the source by the existing partial write operation. -/
@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.Response.Enumeration
open Core.Closure.Generator Machine.Response

/-- Reconstruct a complete candidate, retaining partial-operator failure. -/
def reconstruct (before : Memory) (value : Local) : Option Candidate := do
  let active ← before.frame.loop
  let residual ← ((continuation before.frame active).write active.target value).toOption
  pure ⟨active, value, residual⟩

/-- Decode one value code and reconstruct/check the entire answer. No mutable
search state or caller-supplied fairness schedule is involved. -/
def atCode {Code : Type} [Encodable Code] (present : Code → Local)
    (service : Service) (before : Memory) (index : Nat) : Option Candidate := do
  let code ← Encodable.decode (α := Code) index
  let candidate ← reconstruct before (present code)
  if check service before candidate then some candidate else none

/-- Every code below the bound is visited, including codes after failures. -/
def through {Code : Type} [Encodable Code] (present : Code → Local)
    (service : Service) (before : Memory) (bound : Nat) : List Candidate :=
  (List.range bound).filterMap (atCode present service before)

end Silmaril.Languages.Python.Symbolic.Response.Enumeration
