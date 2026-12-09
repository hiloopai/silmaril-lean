module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs

/-! # Aborts on empty replies and in dead branches

`halt, stop : atom → empty`, `poll : atom → atom + empty` and
`keep : atom → unit` are requests. Over one input atom `x`:
- `haltAbort = abort halt(x)` and `stopAbort = abort stop(x)`: aborts on
  the empty reply of a request;
- `haltLet = let r = halt(x) in abort r`, the sequenced spelling;
- `haltKeep = let r = halt(x) in keep(x)`, any continuation after the empty
  reply;
- `pollAbort = r ← poll(x); case r of inl a ⇒ keep(a) | inr e ⇒ abort e`,
  whose `inr` branch is an impossible local context, and `pollKeep`, the
  same with `keep(x)` there;
- over `x, e` with `e : empty`, `deadAbort = abort e` and `deadKeep = keep(x)`:
  a dead input context.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeAbortExample

open LocallyNameless (Tm)

inductive AbOp where
  | halt
  | stop
  | poll
  | keep
  deriving DecidableEq

instance : HasTy AbOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .halt => .empty
    | .stop => .empty
    | .poll => .coprod (.base ()) .empty
    | .keep => .unit

instance : HasEff AbOp Bool where
  eff
    | _ => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `keep(i); ()`. -/
abbrev keepT {n : Nat} (i : Fin n) : Tm Empty AbOp n := .let₁ (.op .keep (.bv i)) .unit

def haltAbort : Tm Empty AbOp 1 := .abort (.op .halt (.bv 0))
def stopAbort : Tm Empty AbOp 1 := .abort (.op .stop (.bv 0))
def haltLet : Tm Empty AbOp 1 := .let₁ (.op .halt (.bv 0)) (.abort (.bv 0))
def haltKeep : Tm Empty AbOp 1 := .let₁ (.op .halt (.bv 0)) (keepT 1)
def pollAbort : Tm Empty AbOp 1 := .let₁ (.op .poll (.bv 0)) (.case (.bv 0) (keepT 0) (.abort (.bv 0)))
def pollKeep : Tm Empty AbOp 1 := .let₁ (.op .poll (.bv 0)) (.case (.bv 0) (keepT 0) (keepT 2))

/-- `x, e` with `e : empty`. -/
abbrev deadCtx : BoundCtx (Ty Unit) 2 := oneAtom.snoc .empty
def deadAbort : Tm Empty AbOp 2 := .abort (.bv 0)
def deadKeep : Tm Empty AbOp 2 := keepT 1

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeAbortExample
