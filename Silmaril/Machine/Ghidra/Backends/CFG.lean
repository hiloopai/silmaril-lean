module

/-! Control flow and per-instruction observations shared by Ghidra backends.
The operand, action, error and observable state belong to the caller's profile. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Backends

inductive Exit (operand : Type) where
  | ret
  | jump (dst : Nat)
  | branch (cond : operand) (taken fallthrough : Nat)
  deriving Repr, DecidableEq

structure Block (action operand : Type) where
  pc : Nat
  body : List action
  exit : Exit operand
  deriving Repr, DecidableEq

/-- Keep the completed prefix on error. A larger state can include data
memory and an ordered record of reads and writes. -/
structure Run (ε σ : Type) where
  result : Except ε σ
  trace : List (Nat × σ)
  deriving Repr

/-- No successor means return. Fuel counts completed blocks, including
return. Trace entries pair the address just executed with its post-state. -/
def walk {ε σ : Type} (step : Nat → σ → Except ε (Option Nat × σ)) (timeout : ε) :
    Nat → Nat → σ → Run ε σ
  | 0, _, _ => ⟨.error timeout, []⟩
  | n + 1, pc, s =>
    match step pc s with
    | .error err => ⟨.error err, []⟩
    | .ok (none, t) => ⟨.ok t, [(pc, t)]⟩
    | .ok (some dst, t) =>
      let more := walk step timeout n dst t
      ⟨more.result, (pc, t) :: more.trace⟩

end Silmaril.Machine.Ghidra.Backends
