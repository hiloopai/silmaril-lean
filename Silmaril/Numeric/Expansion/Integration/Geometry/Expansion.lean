module

public import Silmaril.Numeric.Expansion.Integration.Geometry.Defs
public import Silmaril.Numeric.Expansion.Defs

/-! # Partial expansion arithmetic for the three geometry plans -/

@[expose] public section

namespace Silmaril.Numeric.Expansion.Geometry

open Ieee754

/-- Encoding may reject coordinates outside a backend's working range. -/
structure Backend (F : Std.Interchange) (α : Type) where
  ops : Ops α
  neg : α → α
  encode : Binary F → Option α

variable {F : Std.Interchange} {α : Type} (t : Backend F α)

/-- Bit separation lets us read a leading sign without summing the expansion. -/
structure Backend.Lawful (b : Bands α) : Prop where
  zero : t.ops.val t.ops.zero = 0
  neg : ∀ x, t.ops.val (t.neg x) = -t.ops.val x
  encode : ∀ x a, Filter.Finite x → t.encode x = some a → t.ops.val a = Filter.value x
  sum : SumExact t.ops
  product : ProductExact t.ops
  separated : SumSeparated t.ops b
  fits : Fits t.ops b

def Backend.arithmetic : Arithmetic (Option (List α)) where
  add x y := do sum? t.ops (← x) (← y)
  sub x y := do sum? t.ops (← x) ((← y).map t.neg)
  mul x y := do product? t.ops (← x) (← y)

def expansion? (q : Packed F) : Option (List α) :=
  t.arithmetic.eval (q.map fun x => (t.encode x).map (fun a => emit t.ops a []))

def refine? (q : Packed F) : Option Ordering :=
  (expansion? t q).map fun xs => sign (t.ops.val (leading t.ops xs))

/-- Use a lawful backend. Any rejected transform selects the signed grid fallback. -/
def adaptive (q : Packed F) : Option Predicate.Answer := decideWith (refine? t) q

end Silmaril.Numeric.Expansion.Geometry
