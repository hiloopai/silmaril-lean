module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs

/-! # Pure atom and product outputs as request arguments

`hash : atom → atom` and `pairOf : atom → atom × atom` are declared pure
with product-generated results (no sum), so they are not tests: their calls
are canonical symbolic values (`Free.app`) whose codes are application
codes. `send : atom → unit` is a request. Over one input atom `x`:
- `viaBind`: `y ← hash(x); send(y); ()`;
- `direct`: `send(hash(x)); ()`;
- `nested`: `send(hash(hash(x))); ()`;
- `fstArg`: `send(let (a, b) = pairOf(x) in a); ()`;
- `original`: `send(x); ()`.

`collideEnv` is a separated environment in which a slot holds an application code.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeArgExample

open LocallyNameless (Tm)

inductive FOp where
  | hash
  | pairOf
  | send
  deriving DecidableEq

instance : HasTy FOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .hash => .base ()
    | .pairOf => .product (.base ()) (.base ())
    | .send => .unit

instance : HasEff FOp Bool where
  eff
    | .send => true
    | _ => false

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `send(v); ()`. -/
abbrev sendT {n : Nat} (v : Tm Empty FOp n) : Tm Empty FOp n := .let₁ (.op .send v) .unit

def viaBind : Tm Empty FOp 1 := .let₁ (.op .hash (.bv 0)) (sendT (.bv 0))
def direct : Tm Empty FOp 1 := sendT (.op .hash (.bv 0))
def nested : Tm Empty FOp 1 := sendT (.op .hash (.op .hash (.bv 0)))
def fstArg : Tm Empty FOp 1 := sendT (.let₂ (.op .pairOf (.bv 0)) (.bv 1))
def original : Tm Empty FOp 1 := sendT (.bv 0)

abbrev twoAtom : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

abbrev in0 : CVal Unit FOp (.base ()) := (Code.input 0 : Code FOp)

/-- `x` as `input 0`, and a second atom slot `y` holding the code of `hash(x)`. -/
noncomputable def collideEnv : Silmaril.Isotope.Semantics.BoundEnv (CVal Unit FOp) twoAtom :=
  (Silmaril.Isotope.Semantics.BoundEnv.snoc (fun i => i.elim0) in0 :
    Silmaril.Isotope.Semantics.BoundEnv (CVal Unit FOp) oneAtom).snoc
    (Code.app FOp.hash (pathTag (LeafPath.here ()) (encode in0)) : Code FOp)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FreeArgExample
