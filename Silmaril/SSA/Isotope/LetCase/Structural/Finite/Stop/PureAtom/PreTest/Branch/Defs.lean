module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Defs

/-! # Tests on one atom slot: abstraction and replacement

Over `PreTest.TSig`, fix an atom slot `x`, for instance the reply of an effectful
request `let x = r(a) in …`. Under `k` binders, `x` is `bv (k + ix)`.

- `replTest ix k R t` replaces every test `test(bv i)` of `x` in `t`, where
  `i = k + ix`, by the term `R`. Under a binder, `k` grows by one and `R` is
  lifted. A test on any other variable, or on a non-variable argument, is kept.
  This is purely syntactic: it compares de Bruijn indices of one fixed slot,
  never atoms.
- `bAbs ix k t` inserts a fresh slot at position `k` and replaces every test of
  `x` by that slot. It is the abstraction of the repeated occurrences of
  `test(x)` to one Boolean slot.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest

open LocallyNameless (Tm)
open PreProd (PTy)


variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α}

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀

/-- A call, with a test of `x` (at index `k + ix`) replaced by `R`. -/
def replOp (ix : Nat) {m : Nat} (k : Nat) (R : Tm Empty Σ' m) :
    Σ' → Tm Empty Σ' m → Tm Empty Σ' m → Tm Empty Σ' m
  | .prim (.inr _) _, .bv i, a' => if i.val = k + ix then R else .op TSig.test a'
  | f, _, a' => .op f a'

/-- Replace every test of the slot `x`, at index `k + ix` under the current
binders, by `R`, lifted under each further binder. -/
def replTest (ix : Nat) : {m : Nat} → Nat → Tm Empty Σ' m → Tm Empty Σ' m → Tm Empty Σ' m
  | _, _, _, .fv x => .fv x
  | _, _, _, .bv i => .bv i
  | _, k, R, .op f a => replOp ix k R f a (replTest ix k R a)
  | _, k, R, .let₁ a b => .let₁ (replTest ix k R a) (replTest ix (k + 1) R.lift b)
  | _, _, _, .unit => .unit
  | _, k, R, .pair a b => .pair (replTest ix k R a) (replTest ix k R b)
  | _, k, R, .let₂ a b => .let₂ (replTest ix k R a) (replTest ix (k + 2) R.lift.lift b)
  | _, k, R, .inl a => .inl (replTest ix k R a)
  | _, k, R, .inr a => .inr (replTest ix k R a)
  | _, k, R, .case e l r =>
    .case (replTest ix k R e) (replTest ix (k + 1) R.lift l) (replTest ix (k + 1) R.lift r)
  | _, k, R, .abort a => .abort (replTest ix k R a)

/-- A call, with a test of `x` read from the fresh slot `k`. -/
def bOp (ix : Nat) {m : Nat} (k : Fin (m + 1)) :
    Σ' → Tm Empty Σ' m → Tm Empty Σ' (m + 1) → Tm Empty Σ' (m + 1)
  | .prim (.inr _) _, .bv i, a' => if i.val = k.val + ix then .bv k else .op TSig.test a'
  | f, _, a' => .op f a'

/-- Insert a fresh slot at position `k` and read every test of `x` from it. -/
def bAbs (ix : Nat) : {m : Nat} → Fin (m + 1) → Tm Empty Σ' m → Tm Empty Σ' (m + 1)
  | _, _, .fv x => .fv x
  | _, k, .bv i => .bv (k.succAbove i)
  | _, k, .op f a => bOp ix k f a (bAbs ix k a)
  | _, k, .let₁ a b => .let₁ (bAbs ix k a) (bAbs ix k.succ b)
  | _, _, .unit => .unit
  | _, k, .pair a b => .pair (bAbs ix k a) (bAbs ix k b)
  | _, k, .let₂ a b => .let₂ (bAbs ix k a) (bAbs ix k.succ.succ b)
  | _, k, .inl a => .inl (bAbs ix k a)
  | _, k, .inr a => .inr (bAbs ix k a)
  | _, k, .case e l r => .case (bAbs ix k e) (bAbs ix k.succ l) (bAbs ix k.succ r)
  | _, k, .abort a => .abort (bAbs ix k a)

/-- The left branch of `case test(x)` with every test of `x` known: `inl` of the
branch payload. Here `x` is slot `ix` outside the case. -/
abbrev knownL {m : Nat} (ix : Nat) (M : Tm Empty Σ' (m + 1)) : Tm Empty Σ' (m + 1) :=
  replTest ix 1 (.inl (.bv 0)) M

/-- The right branch, with every test of `x` known: `inr` of the payload. -/
abbrev knownR {m : Nat} (ix : Nat) (N : Tm Empty Σ' (m + 1)) : Tm Empty Σ' (m + 1) :=
  replTest ix 1 (.inr (.bv 0)) N

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest
