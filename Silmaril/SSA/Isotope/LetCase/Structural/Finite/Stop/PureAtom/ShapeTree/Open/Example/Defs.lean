module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open.Defs

/-! # An earlier compound input, inspected with a later input present

`look : atom → atom + unit` is declared pure; `keep : atom → unit` is a
request. Over the inputs `p : atom × atom` and a later `y : atom`:
- `pick = let (a, b) = p in case look(b) of inl _ ⇒ keep(a) | inr _ ⇒ keep(y)`:
  the nested component `b` keys a pure test and `a` is a request argument;
- `pickB`: the same, keeping `b` instead of `a`.
Over the inputs `e : empty` and `x : atom`, `deadKeep = keep(x)` and
`deadUnit = ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.OpenExample

open LocallyNameless (Tm)

inductive CpOp where
  | look
  | keep
  deriving DecidableEq

instance : HasTy CpOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .look => .coprod (.base ()) .unit
    | .keep => .unit

instance : HasEff CpOp Bool where
  eff
    | .look => false
    | .keep => true

theorem look_trg : instrTrg (τ := Ty Unit) CpOp.look = .coprod (.base ()) .unit := rfl

/-- `p : atom × atom, y : atom`. -/
abbrev inputs : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc (.product (.base ()) (.base ()))).snoc (.base ())

/-- `keep(i); ()`. -/
abbrev keepT {n : Nat} (i : Fin n) : Tm Empty CpOp n := .let₁ (.op .keep (.bv i)) .unit

/-- `let (a, b) = p in case look(b) of inl _ ⇒ keep(i) | inr _ ⇒ keep(y)`. -/
abbrev pickWith (i : Fin 5) : Tm Empty CpOp 2 := .let₂ (.bv 1) (.case (.op .look (.bv 0)) (keepT i) (keepT 3))

def pick : Tm Empty CpOp 2 := pickWith 2
def pickB : Tm Empty CpOp 2 := pickWith 1

/-- `e : empty, x : atom`. -/
abbrev deadInputs : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc .empty).snoc (.base ())

def deadKeep : Tm Empty CpOp 2 := keepT 0
def deadUnit : Tm Empty CpOp 2 := .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.OpenExample
