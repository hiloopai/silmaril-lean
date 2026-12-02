module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Defs

/-! # ANF programs over nested pure arguments

`s0 : atom → B`, `s : B → B` and `t2 : B → unit + unit` (with
`B = unit + unit`) and `test : atom → unit + unit` are declared pure with sum
results; `pp : atom → atom × atom` is declared pure with a product result;
`send : B → unit` and `keep : atom → unit` are requests. Over one input atom
`x`, `progs i` is:
- `0`: `send(s(s(s0(x)))); ()`;
- `1`: `let (a, b) = pp(x) in case test(a) of inl _ ⇒ keep(b); () | inr _ ⇒ ()`;
- `2`: `case t2(s(s0(x))) of inl _ ⇒ keep(x); () | inr _ ⇒ ()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFExample

open LocallyNameless (Tm)

abbrev boolTy : Ty Unit := .coprod .unit .unit

inductive NOp where
  | s0
  | s
  | t2
  | test
  | pp
  | send
  | keep
  deriving DecidableEq

instance : HasTy NOp (Ty Unit) where
  src
    | .s => boolTy
    | .t2 => boolTy
    | .send => boolTy
    | _ => .base ()
  trg
    | .s0 => boolTy
    | .s => boolTy
    | .t2 => boolTy
    | .test => boolTy
    | .pp => .product (.base ()) (.base ())
    | _ => .unit

instance : HasEff NOp Bool where
  eff
    | .send => true
    | .keep => true
    | _ => false

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

abbrev keepT {n : Nat} (v : Tm Empty NOp n) : Tm Empty NOp n := .let₁ (.op .keep v) .unit

def progs : Fin 3 → Tm Empty NOp 1
  | 0 => .let₁ (.op .send (.op .s (.op .s (.op .s0 (.bv 0))))) .unit
  | 1 => .let₂ (.op .pp (.bv 0)) (.case (.op .test (.bv 1)) (keepT (.bv 1)) .unit)
  | 2 => .case (.op .t2 (.op .s (.op .s0 (.bv 0)))) (keepT (.bv 1)) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFExample
