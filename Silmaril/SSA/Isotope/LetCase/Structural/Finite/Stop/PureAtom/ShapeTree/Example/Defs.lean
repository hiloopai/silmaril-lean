module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs

/-! # Two nested shape requests with a re-test at a different depth

`look : atom → atom + unit` is declared pure; `fetch : atom → (atom × atom) +
atom`, `keep : atom → unit` and `halt : atom → empty` are requests. Over one
input atom `x`:

  `r ← fetch(x)`; at `inl (a, b)`: `case look(a) of`
    `inl y ⇒ r' ← fetch(b)`; at `inl (a', b')`: `X`; at `inr c'`: `keep(c')`
    `inr _ ⇒ ()`
  at `inr c`: `()`.

The second request's argument `b` and the test key `a` are nested components
of the first reply. The innermost branch `X`, over `x, b, a, y, b', a'`, is:
- `retest`: `case look(a) of inl _ ⇒ keep(a') | inr _ ⇒ ()`, testing
  `look(a)` a second time, two shape requests deeper;
- `pruned`: `keep(a')`, testing `look(a)` once;
- `changed`: `keep(b')`.
`halts` is `r ← halt(x); ·`, whose reply type has no shape.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeExample

open LocallyNameless (Tm)

/-- `(atom × atom) + atom`. -/
abbrev replyTy : Ty Unit := .coprod (.product (.base ()) (.base ())) (.base ())

inductive StOp where
  | look
  | fetch
  | keep
  | halt
  deriving DecidableEq

instance : HasTy StOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .look => .coprod (.base ()) .unit
    | .fetch => replyTy
    | .keep => .unit
    | .halt => .empty

instance : HasEff StOp Bool where
  eff
    | .look => false
    | _ => true

theorem look_trg : instrTrg (τ := Ty Unit) StOp.look = .coprod (.base ()) .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
/-- `x, b, a`. -/
abbrev cAB : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())
/-- `x, b, a, y`. -/
abbrev cY : BoundCtx (Ty Unit) 4 := cAB.snoc (.base ())
/-- `x, b, a, y, b', a'`. -/
abbrev cAB' : BoundCtx (Ty Unit) 6 := (cY.snoc (.base ())).snoc (.base ())

abbrev shAB : Shape replyTy := .inl (.pair (.atom ()) (.atom ()))
abbrev shC : Shape replyTy := .inr (.atom ())

/-- A return leaf `()`. -/
def uLeaf {n : Nat} {Γ : BoundCtx (Ty Unit) n} : LeafFill StOp Γ .unit := ⟨0, Fin.elim0, .unit, .unit⟩

/-- `keep(v); ()`. -/
abbrev keepT {n : Nat} {Γ : BoundCtx (Ty Unit) n} (v : Symbol Γ (.base ())) : ShapeTree StOp Γ :=
  .req .keep v (fun _ => .leaf)

/-- The fill of `keepT`. -/
def keepF {n : Nat} {Γ : BoundCtx (Ty Unit) n} (v : Symbol Γ (.base ())) : (keepT v).Fill .unit :=
  fun _ => uLeaf

/-- Branches at `inl (a, b)` and `inr c`. -/
def br {n : Nat} {Γ : BoundCtx (Ty Unit) n} (X : ShapeTree StOp ((Γ.snoc (.base ())).snoc (.base ())))
    (Y : ShapeTree StOp (Γ.snoc (.base ()))) : (s : Shape replyTy) → ShapeTree StOp (s.extend Γ).2
  | .inl (.pair (.atom ()) (.atom ())) => X
  | .inr (.atom ()) => Y

def brF {n : Nat} {Γ : BoundCtx (Ty Unit) n} {X : ShapeTree StOp ((Γ.snoc (.base ())).snoc (.base ()))}
    {Y : ShapeTree StOp (Γ.snoc (.base ()))} (FX : X.Fill .unit) (FY : Y.Fill .unit) :
    (s : Shape replyTy) → (br X Y s).Fill .unit
  | .inl (.pair (.atom ()) (.atom ())) => FX
  | .inr (.atom ()) => FY

/-- `case look(a) of inl _ ⇒ keep(a') | inr _ ⇒ ()`. -/
def retest : ShapeTree StOp cAB' := .node .look (.var 3 () rfl) look_trg (keepT (.var 1 () rfl)) .leaf
def retestF : retest.Fill .unit := (keepF (Γ := cAB'.snoc (.base ())) (.var 1 () rfl), uLeaf)
def pruned : ShapeTree StOp cAB' := keepT (.var 0 () rfl)
def prunedF : pruned.Fill .unit := keepF (.var 0 () rfl)
def changed : ShapeTree StOp cAB' := keepT (.var 1 () rfl)
def changedF : changed.Fill .unit := keepF (.var 1 () rfl)

/-- `r' ← fetch(b)` with `X` at `inl (a', b')` and `keep(c')` at `inr c'`. -/
def second (X : ShapeTree StOp cAB') : ShapeTree StOp cY :=
  .req .fetch (.var 2 () rfl) (br X (keepT (.var 0 () rfl)))

def secondF {X : ShapeTree StOp cAB'} (FX : X.Fill .unit) : (second X).Fill .unit :=
  brF FX (keepF (Γ := cY.snoc (.base ())) (.var 0 () rfl))

/-- `case look(a) of inl y ⇒ second X | inr _ ⇒ ()`. -/
def mid (X : ShapeTree StOp cAB') : ShapeTree StOp cAB := .node .look (.var 0 () rfl) look_trg (second X) .leaf

def midF {X : ShapeTree StOp cAB'} (FX : X.Fill .unit) : (mid X).Fill .unit :=
  (secondF FX, uLeaf (Γ := cAB.snoc .unit))

/-- The whole program. -/
def prog (X : ShapeTree StOp cAB') : ShapeTree StOp oneAtom := .req .fetch (.var 0 () rfl) (br (mid X) .leaf)

def progF {X : ShapeTree StOp cAB'} (FX : X.Fill .unit) : (prog X).Fill .unit :=
  brF (midF FX) (uLeaf (Γ := oneAtom.snoc (.base ())))

/-- `r ← halt(x); ·`: no reply shape. -/
def halts : ShapeTree StOp oneAtom := .req .halt (.var 0 () rfl) (fun s => nomatch s)
def haltsF : halts.Fill .unit := fun s => nomatch s

/-- `()`. -/
def unitT : ShapeTree StOp oneAtom := .leaf
def unitF : unitT.Fill .unit := uLeaf

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeExample
