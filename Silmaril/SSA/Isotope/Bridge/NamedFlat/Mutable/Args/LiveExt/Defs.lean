module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.LivePerm.Defs

/-! # Live-out selections that add new registers

A live-out selection may name a register that the uninstrumented source
never mentions. Attaching the selection makes that register a free read of
the live-out table, so the versioner adds it to the support. It becomes an
extra packet slot and an extra initial input.

**New registers** (`extra : List (V × Ty α)`). Each has a declared type and
must be **untouched** by the source (`Untouched source x`): it does not occur
in the entry, as a block formal, or anywhere in a block body (no read, no
write, no binder). Each new register gets an explicit input slot in the
entry packet, quantified like every other input. No default value is
invented.

**Typing with the new registers** (`extCtx extra Γ`). The path environment
`Γ` is extended with the declared types of the new registers. Because the
source never touches them, they keep these types along every path.

**The residual exit invariant** (`oldFields extra fields`). The selection
without the new registers. #8322's exit invariant `liveInvD` is checked
for it on the source. The side conditions for the new registers at the
selected exits then follow.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL

universe w

variable {V K : Type w} {F : Type}

/-- Every name occurring in a value. -/
def valNames : Val V → List V
  | .var x => [x]
  | .unit => []
  | .pair a b => valNames a ++ valNames b

/-- Every name occurring in an operand. -/
def opNames : Op V F → List V
  | .val a | .app _ a | .inl a | .inr a | .abort a => valNames a

/-- Every name occurring in a terminator: reads and branch binders. -/
def termNames : CFG.Term V K F → List V
  | .br _ a => valNames a
  | .case o x t y u => opNames o ++ x :: y :: (termNames t ++ termNames u)

/-- Every name occurring in a body: reads, writes and binders. -/
def bodyNames : CFG.Body V K F → List V
  | .let1 x o b => x :: opNames o ++ bodyNames b
  | .let2 x y o b => x :: y :: opNames o ++ bodyNames b
  | .term t => termNames t

/-- **`x` is untouched by the source**: absent from the entry, from every
formal and from every block body. -/
def Untouched [DecidableEq V] (g : CFG V K F) (x : V) : Bool :=
  !((bodyNames g.entry).contains x) &&
    g.blocks.all fun item => decide (item.2.param ≠ x) && !((bodyNames item.2.body).contains x)

/-- **Set `x := c` in a transfer's store.** The frame of an untouched
register. -/
def frameT {α : Type w} [DecidableEq V] (x : V) (c : α) (t : CFG.Cyclic.Transfer V K α) :
    CFG.Cyclic.Transfer V K α :=
  (t.1, t.2.1, upd t.2.2 x c)

variable {α : Type}

/-- **The path environment with the new registers at their declared types.** -/
def extCtx [DecidableEq V] (extra : List (V × Ty α)) (Γ : TyCtx V α) : TyCtx V α :=
  fun x => (extra.lookup x).or (Γ x)

/-- **The residual selection**: each exit's selection without the new
registers. -/
def oldFields [DecidableEq V] (extra : List (V × Ty α)) (fields : K → List (V × Ty α)) : K → List (V × Ty α) :=
  fun k => (fields k).filter fun e => !((extra.map Prod.fst).contains e.1)

end Silmaril.Isotope.Bridge.NamedFlat
