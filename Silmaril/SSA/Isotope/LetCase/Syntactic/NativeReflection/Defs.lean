module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Defs

/-! # Assembling the packed environment of closed syntax

`boundAssembleTm n` is the nested pair `pair (… pair () x_{n-1} …) x₀` of the
bound variables, of type `boundProd β`. `envAssembleTm n = pair () (…)` adds
the empty free context.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

/-- The nested pair of the bound variables. -/
def boundAssembleTm : (n : Nat) → Tm Empty Φ n
  | 0 => .unit
  | n + 1 => .pair (Tm.lift (boundAssembleTm n)) (.bv 0)

/-- The nested product type of a bound context, newest component on the right. -/
def boundProd : {n : Nat} → BoundCtx τ n → τ
  | 0, .nil => unit
  | _ + 1, .snoc β A => product (boundProd β) A

/-- The packed closed environment: `pair () (boundAssembleTm n)`. -/
abbrev envAssembleTm (n : Nat) : Tm Empty Φ n := .pair .unit (boundAssembleTm n)

end Silmaril.Isotope.LetCase.Syntactic
