module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs

/-! # Declared-pure atom operators and an effectful consumer -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `succ` and `join` are declared pure and return atoms; `send` is a request. -/
inductive AtomOp where
  | succ
  | join
  | send
  deriving DecidableEq

instance : HasTy AtomOp (Ty Unit) where
  src
    | .succ => .base ()
    | .join => .product (.base ()) (.base ())
    | .send => .base ()
  trg
    | .succ => .base ()
    | .join => .base ()
    | .send => .unit

/-- `succ` and `join` pass the purity test `false`. -/
instance : HasEff AtomOp Bool where
  eff
    | .succ => false
    | .join => false
    | .send => true

/-- One atom slot. -/
abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

abbrev Value := Free AtomOp false oneAtom (.base ())

/-- The input atom. -/
def input : Value := .var 0 () rfl

def succ (x : Value) : Value := .app AtomOp.succ rfl (prodTy_base ()) () (.here ()) x

def join (x y : Value) : Value := .app AtomOp.join rfl (prodTy_base ()) () (.here ()) (.pair x y)

/-- Bind `succ a` once and use it twice. -/
def shared : Tm Empty AtomOp 1 := .let₁ (.op .succ (.bv 0)) (.op .join (.pair (.bv 0) (.bv 0)))

def callDerivation : Derivation AtomOp Γ₀ oneAtom (.op .succ (.bv 0)) (.base ()) :=
  .op (f := AtomOp.succ) (varDerivation (Φ := AtomOp) 0 rfl)

def bodyDerivation :
    Derivation AtomOp Γ₀ (oneAtom.snoc (.base ())) (.op .join (.pair (.bv 0) (.bv 0))) (.base ()) :=
  .op (f := AtomOp.join) (.pair (varDerivation 0 rfl) (varDerivation 0 rfl))

def sharedDerivation : Derivation AtomOp Γ₀ oneAtom shared (.base ()) :=
  .let₁ callDerivation bodyDerivation

/-- Send a pure value. -/
def sendDerivation (x : Value) : Derivation AtomOp Γ₀ oneAtom (.op .send x.term) .unit :=
  .op (f := AtomOp.send) x.derivation

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Example
