module

public import Silmaril.SSA.Sail.Source.Defs

/-! # Append a copy of the first bit of a decreasing vector -/

@[expose] public section

namespace Silmaril.Sail.Source.Examples

open Silmaril.Sail.BitVec (Width)

abbrev n : NExp 1 := .var 0
abbrev first : NExp 1 := .sub n (.lit 1)

/-- In the manual's notation, `x : [x[sizeof ('n - 1)]]`. -/
def copyFirst : Expr 1 :=
  .concat (.var 0) (.singleton .dec (.index (.var 0) (.sizeof first)))

def extended (w : Width) : Width := ⟨1 + w.val, Nat.add_pos_left Nat.zero_lt_one _⟩

/-- The declaration asks for 1 + n. Concatenation produces n + 1. -/
def typedCopyFirst (ρ : Valuation 1) (w : Width) (hn : ρ 0 = (w.val : Int)) :
    Typed ρ [Ty.bits .dec w] (Ty.bits .dec (extended w)) :=
  let x : Typed ρ [Ty.bits .dec w] (Ty.bits .dec w) := .var 0 rfl
  let ok : (Shape.canonical .dec w).Contains (first.eval ρ) := by
    simp [Shape.Contains, Shape.offset, Shape.canonical, NExp.eval, hn, w.property]
  let b := Typed.index x (.sizeof first) ok
  let y : Typed ρ [Ty.bits .dec w] (Ty.bits .dec ⟨w.val + 1, Nat.succ_pos _⟩) :=
    .concat x (.singleton .dec b) rfl
  y.cast (congrArg (Ty.bits .dec) (Subtype.ext (Nat.add_comm _ _)))

end Silmaril.Sail.Source.Examples
