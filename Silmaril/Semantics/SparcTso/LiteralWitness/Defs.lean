module

public import Silmaril.Semantics.SparcTso.Phased.Defs
public import Silmaril.Semantics.SparcTso.Footprint.Defs

/-!
# SPARC TSO §3.6: the literal-reading witness, definitions

One location `x = ()` with values in `ℕ`; `σ_v = [x:v, x̄:0₀]`. `α` reads `x = 0`
forever from `σ₀`; `β` runs `x̄ := 1 → x := 1` from `σ₀` to `σ₁` and then reads `x = 1`
forever.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso.LiteralWitness

open Pomset BState Phased

/-- `[x:v, x̄:0₀]`. -/
def st (v : ℕ) : BState Unit ℕ
  | .glob _ => some v
  | .buf _ => some .zero

/-- The read pomset `{x = v}`. -/
abbrev readP (v : ℕ) : TPomset Unit ℕ := single (.read () v)

/-- The pomset `x̄ := 1 → x := 1`. -/
abbrev writeP : TPomset Unit ℕ := ofList [.bufWrite () 1, .write () 1]

/-- Read `x = 0` forever from `σ₀`. -/
def α : ℕ → Triple Unit ℕ (BState Unit ℕ) := fun _ => (st 0, readP 0, st 0)

/-- Write `x := 1`, then read `x = 1` forever. -/
def β : ℕ → Triple Unit ℕ (BState Unit ℕ)
  | 0 => (st 0, writeP, st 1)
  | _ + 1 => (st 1, readP 1, st 1)

end Silmaril.Semantics.SparcTso.LiteralWitness
