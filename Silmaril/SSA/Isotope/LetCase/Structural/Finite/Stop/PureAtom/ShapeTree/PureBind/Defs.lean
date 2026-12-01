module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs

/-! # A bound Boolean pure result, passed on and re-tested after effects

`isOn : atom → unit + unit` is declared pure; `ping : atom → atom`,
`send : unit + unit → unit` and `keep : atom → unit` are requests. Over one
input atom `x`:

- `prog = let b = isOn(x) in r ← ping(x); s ← send(b);`
  `case isOn(x) of inl _ ⇒ keep(r) | inr _ ⇒ ()`: the bound Boolean is a
  request argument, and the same key is called again after two effects;
- `progB`: the same, testing `b` instead of calling `isOn(x)` again;
- `progC`: the same as `prog`, sending `inl ()` instead of `b`;
- `progR`: the same as `prog`, sending `isOn(x)` instead of `b`: the bound
  call is repeated as a request argument after `ping(x)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureBindExample

open LocallyNameless (Tm)

abbrev boolTy : Ty Unit := .coprod .unit .unit

inductive PbOp where
  | isOn
  | ping
  | send
  | keep
  deriving DecidableEq

instance : HasTy PbOp (Ty Unit) where
  src
    | .send => boolTy
    | _ => .base ()
  trg
    | .isOn => boolTy
    | .ping => .base ()
    | .send => .unit
    | .keep => .unit

instance : HasEff PbOp Bool where
  eff
    | .isOn => false
    | _ => true

theorem isOn_trg : instrTrg (τ := Ty Unit) PbOp.isOn = .coprod .unit .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `keep(i); ()`. -/
abbrev keepT {n : Nat} (i : Fin n) : Tm Empty PbOp n := .let₁ (.op .keep (.bv i)) .unit

/-- `r ← ping(x); s ← send(v); case t of inl _ ⇒ keep(r) | inr _ ⇒ ()`, over
`Γ, b`; `v` is over `Γ, b, r` and `t` over `Γ, b, r, s`, with `x` the slot
before `b`. -/
abbrev body (v : Tm Empty PbOp 3) (t : Tm Empty PbOp 4) : Tm Empty PbOp 2 :=
  .let₁ (.op .ping (.bv 1)) (.let₁ (.op .send v) (.case t (keepT 2) .unit))

def prog : Tm Empty PbOp 1 := .let₁ (.op .isOn (.bv 0)) (body (.bv 1) (.op .isOn (.bv 3)))
def progB : Tm Empty PbOp 1 := .let₁ (.op .isOn (.bv 0)) (body (.bv 1) (.bv 2))
def progC : Tm Empty PbOp 1 := .let₁ (.op .isOn (.bv 0)) (body (.inl .unit) (.op .isOn (.bv 3)))
def progR : Tm Empty PbOp 1 := .let₁ (.op .isOn (.bv 0)) (body (.op .isOn (.bv 2)) (.op .isOn (.bv 3)))

/-- `body` with a hole for the sent value, over `x, b, h`. -/
abbrev reuseHole : Tm Empty PbOp 3 :=
  .let₁ (.op .ping (.bv 2)) (.let₁ (.op .send (.bv 1)) (.case (.op .isOn (.bv 4)) (keepT 2) .unit))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureBindExample
