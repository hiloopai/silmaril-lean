module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs

/-! # Dispatch keys on pure outputs

`hash : atom → atom` is declared pure with an atom result, so `hash(x)` is a
canonical symbolic value; `test : atom → unit + unit` is declared pure with a
sum result, so it is a test. `ping : atom → atom` and `keep : atom → unit`
are requests. Over one input atom `x`:
- `caseProg`: `case test(hash(x)) of inl _ ⇒ keep(x); () | inr _ ⇒ ()`;
- `letProg`: `let q = test(hash(x)) in case q of inl _ ⇒ keep(x); () | inr _ ⇒ ()`;
- `progOf X`: `case test(hash(x)) of inl _ ⇒ (r ← ping(x); X) | inr _ ⇒ ()`, with
  `retest` (the key tested again after the request) and `pruned` (`keep(x)`).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeKeyExample

open LocallyNameless (Tm)

inductive KOp where
  | hash
  | test
  | ping
  | keep
  deriving DecidableEq

instance : HasTy KOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .hash => .base ()
    | .test => .coprod .unit .unit
    | .ping => .base ()
    | .keep => .unit

instance : HasEff KOp Bool where
  eff
    | .hash => false
    | .test => false
    | _ => true

theorem test_trg : instrTrg (τ := Ty Unit) KOp.test = .coprod .unit .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev twoAtom : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

/-- `keep(v); ()`. -/
abbrev keepT {n : Nat} (v : Tm Empty KOp n) : Tm Empty KOp n := .let₁ (.op .keep v) .unit

def caseProg : Tm Empty KOp 1 := .case (.op .test (.op .hash (.bv 0))) (keepT (.bv 1)) .unit
def letProg : Tm Empty KOp 1 := .let₁ (.op .test (.op .hash (.bv 0))) (.case (.bv 0) (keepT (.bv 2)) .unit)

def progOf (X : Tm Empty KOp 2) : Tm Empty KOp 1 :=
  .case (.op .test (.op .hash (.bv 0))) (Tm.lift (.let₁ (.op .ping (.bv 0)) X)) .unit

/-- Over `x, r`: the key `test(hash(x))` tested again. -/
def retest : Tm Empty KOp 2 := .case (.op .test (.op .hash (.bv 1))) (keepT (.bv 2)) .unit
def pruned : Tm Empty KOp 2 := keepT (.bv 1)

abbrev in0 : CVal Unit KOp (.base ()) := (Code.input 0 : Code KOp)

/-- `x` as `input 0`, and `y` holding the code of `hash(x)`: separated, but
not an input environment. -/
noncomputable def collideEnv : Silmaril.Isotope.Semantics.BoundEnv (CVal Unit KOp) twoAtom :=
  (Silmaril.Isotope.Semantics.BoundEnv.snoc (fun i => i.elim0) in0 :
    Silmaril.Isotope.Semantics.BoundEnv (CVal Unit KOp) oneAtom).snoc
    (Code.app KOp.hash (pathTag (LeafPath.here ()) (encode in0)) : Code KOp)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeKeyExample
