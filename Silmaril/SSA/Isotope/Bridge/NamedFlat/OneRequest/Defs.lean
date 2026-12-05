module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Defs

/-! # One-request named RTL blocks

Boolean checks on the written named RTL syntax (`SSA.LambdaRTL.CFG`):

- `callFree`: an operand, terminator or body contains no primitive
  application `app f a`. It may still use values, injections, `abort`, `case`
  and jumps.
- `Body.oneRequest`: the block body is `x := f(a); β` with a call-free rest
  `β`.
- `CFG.oneRequestBlocks`: every block of the table has this form. The entry
  is not constrained.
-/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL

universe v w

variable {V K : Type w} {F : Type v}

/-- The operand is not a primitive application. -/
def Op.callFree : Op V F → Bool
  | .app _ _ => false
  | _ => true

/-- The terminator contains no primitive application. -/
def CFG.Term.callFree : CFG.Term V K F → Bool
  | .br _ _ => true
  | .case o _ t _ u => o.callFree && t.callFree && u.callFree

/-- The body contains no primitive application. -/
def CFG.Body.callFree : CFG.Body V K F → Bool
  | .let1 _ o β => o.callFree && β.callFree
  | .let2 _ _ o β => o.callFree && β.callFree
  | .term τ => τ.callFree

/-- **A one-request RTL block**: `x := f(a); β` with a call-free rest. -/
def CFG.Body.oneRequest : CFG.Body V K F → Bool
  | .let1 _ (.app _ _) β => β.callFree
  | _ => false

/-- Every block of the table is a one-request block. -/
def CFG.oneRequestBlocks (graph : CFG V K F) : Bool :=
  graph.blocks.all fun item => item.2.body.oneRequest

end Silmaril.SSA.LambdaRTL
