module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs

/-! # A let-bound computation with a nested reply and a constructed return

`look : atom → atom + unit` is declared pure; `fetch : atom → (atom × atom) +
atom` and `keep : atom → unit` are requests. Over one input atom `x`:

- `m = case look(x) of`
    `inl y ⇒ r ← fetch(y); case r of inl p ⇒ (let (a, b) = p in inl b) | inr c ⇒ inr c`
    `inr _ ⇒ inr x`,
  a computation of type `atom + atom` whose request argument is a pinned
  payload, whose reply is inspected two levels deep, and which returns
  injections built from nested payloads;
- `k = case z of inl u ⇒ keep(u) | inr w ⇒ (case look(w) of inl _ ⇒ keep(w) | inr _ ⇒ ())`,
  a continuation passing the returned atom to a request or keying a test
  with it;
- `prog = let z = m in k`;
- `inlined`: the same with `k` written out at each return of `m`;
- `changed`: `inlined` keeping `a` instead of `b`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeBindExample

open LocallyNameless (Tm)

/-- `(atom × atom) + atom`. -/
abbrev replyTy : Ty Unit := .coprod (.product (.base ()) (.base ())) (.base ())
/-- `atom + atom`, the type of the bound value. -/
abbrev valTy : Ty Unit := .coprod (.base ()) (.base ())

inductive BdOp where
  | look
  | fetch
  | keep
  deriving DecidableEq

instance : HasTy BdOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .look => .coprod (.base ()) .unit
    | .fetch => replyTy
    | .keep => .unit

instance : HasEff BdOp Bool where
  eff
    | .look => false
    | _ => true

theorem look_trg : instrTrg (τ := Ty Unit) BdOp.look = .coprod (.base ()) .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `keep(v); ()`. -/
abbrev keepT {n : Nat} (i : Fin n) : Tm Empty BdOp n := .let₁ (.op .keep (.bv i)) .unit

/-- The inspection of the reply `r`, over `x, y, r`, with what each branch
does at `inl (a, b)` (over `x, y, r, p, a, b`) and at `inr c` (over
`x, y, r, c`). -/
abbrev inspect (atAB : Tm Empty BdOp 6) (atC : Tm Empty BdOp 4) : Tm Empty BdOp 3 :=
  .case (.bv 0) (.let₂ (.bv 0) atAB) atC

/-- `case look(x) of inl y ⇒ (r ← fetch(y); inspect) | inr u ⇒ atR`. -/
abbrev outer (body : Tm Empty BdOp 3) (atR : Tm Empty BdOp 2) : Tm Empty BdOp 1 :=
  .case (.op .look (.bv 0)) (.let₁ (.op .fetch (.bv 0)) body) atR

def m : Tm Empty BdOp 1 := outer (inspect (.inl (.bv 0)) (.inr (.bv 0))) (.inr (.bv 1))

def k : Tm Empty BdOp 2 :=
  .case (.bv 0) (keepT 0) (.case (.op .look (.bv 0)) (keepT 1) .unit)

def prog : Tm Empty BdOp 1 := .let₁ m k

/-- `case look(w) of inl _ ⇒ keep(w) | inr _ ⇒ ()`, with `w` the newest slot. -/
abbrev testKeep {n : Nat} (w : Fin n) : Tm Empty BdOp n := .case (.op .look (.bv w)) (keepT w.succ) .unit

def inlined : Tm Empty BdOp 1 := outer (inspect (keepT 0) (testKeep 0)) (testKeep 1)

def changed : Tm Empty BdOp 1 := outer (inspect (keepT 1) (testKeep 0)) (testKeep 1)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeBindExample
