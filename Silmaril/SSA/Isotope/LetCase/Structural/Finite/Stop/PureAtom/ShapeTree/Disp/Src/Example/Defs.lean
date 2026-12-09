module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Defs

/-! # Source terms over a nested sum-of-product pure result

`look : atom → S` is declared pure, with `S = (atom × atom) + (atom + unit)`;
`ping : atom → atom`, `send : S → unit` and `keep : atom → unit` are
requests. Over one input atom `x`:
- `orig`: `let q = look(x) in r ← ping(x); send(q); ()`, the whole result
  sent after an intervening request;
- `recon`: `case look(x) of inl p ⇒ r ← ping(x); send(inl p); ()`
  `| inr w ⇒ r ← ping(x); send(inr w); ()`, the value reconstructed per tag;
- `retest`: `let q = look(x) in r ← ping(x); case look(x) of inl p ⇒ send(inl p); ()`
  `| inr w ⇒ send(inr w); ()`, the same call tested again after the request;
  `retestQ` tests `q` instead;
- `keepA`/`keepB`: `case look(x) of inl p ⇒ (let (a, b) = p in keep(a); ()) | inr _ ⇒ ()`,
  and the same keeping the other component of the pair.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SrcExample

open LocallyNameless (Tm)

abbrev prodTy : Ty Unit := .product (.base ()) (.base ())
abbrev innerTy : Ty Unit := .coprod (.base ()) .unit
abbrev S : Ty Unit := .coprod prodTy innerTy

inductive SOp where
  | look
  | ping
  | send
  | keep
  deriving DecidableEq

instance : HasTy SOp (Ty Unit) where
  src
    | .send => S
    | _ => .base ()
  trg
    | .look => S
    | .ping => .base ()
    | _ => .unit

instance : HasEff SOp Bool where
  eff
    | .look => false
    | _ => true

theorem look_trg : instrTrg (τ := Ty Unit) SOp.look = .coprod prodTy innerTy := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `send(v); ()`. -/
abbrev sendT {n : Nat} (v : Tm Empty SOp n) : Tm Empty SOp n := .let₁ (.op .send v) .unit

def orig : Tm Empty SOp 1 :=
  .let₁ (.op .look (.bv 0)) (.let₁ (.op .ping (.bv 1)) (sendT (.bv 1)))

def recon : Tm Empty SOp 1 :=
  .case (.op .look (.bv 0))
    (.let₁ (.op .ping (.bv 1)) (sendT (.inl (.bv 1))))
    (.let₁ (.op .ping (.bv 1)) (sendT (.inr (.bv 1))))

/-- The retest, on a key term `e` over `x, q, r`. -/
abbrev retestOn (e : Tm Empty SOp 3) : Tm Empty SOp 1 :=
  .let₁ (.op .look (.bv 0)) (.let₁ (.op .ping (.bv 1))
    (.case e (sendT (.inl (.bv 0))) (sendT (.inr (.bv 0)))))

def retest : Tm Empty SOp 1 := retestOn (.op .look (.bv 2))
def retestQ : Tm Empty SOp 1 := retestOn (.bv 1)

/-- Keep one component of the pair payload. -/
abbrev keepOn (i : Fin 4) : Tm Empty SOp 1 :=
  .case (.op .look (.bv 0)) (.let₂ (.bv 0) (.let₁ (.op .keep (.bv i)) .unit)) .unit

def keepA : Tm Empty SOp 1 := keepOn 1
def keepB : Tm Empty SOp 1 := keepOn 0

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SrcExample
