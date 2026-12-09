module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Rules.Defs
public import Silmaril.Computability.BusyBeaver.ZFC.Code.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Checker.Defs

/-! # Explicit checker codes from an explicit axiom-leaf code

Queries are `pair scope (pair certificate (pair (encList context) goal))`. Given a concrete
code for the axiom-leaf test, `step` computes the premise queries of `checkStep` and
`checker` runs the recursion with `treeRec`. `AxiomLeafCode` is data; this module does not
construct a value of it.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.CheckerCode

open Nat.Partrec (Code)
open PartrecCode RuleCode
open Silmaril.Logic.Halting.ZFC.Certificates

/-- A concrete code for the numeric axiom-leaf test, returning zero on acceptance. -/
structure AxiomLeafCode where
  code : Code
  eval_eq : ∀ scope payload goal, code.eval (Nat.pair scope (Nat.pair payload goal)) =
    Part.some (if Godel.checkAxiomCode scope payload goal then 0 else 1)

/-- Encode a numeric checker query. -/
def encQuery (q : Godel.CheckQuery) : Nat :=
  Nat.pair q.1 (Nat.pair q.2.1 (Nat.pair (encList q.2.2.1) q.2.2.2))

/-- Read a numeric checker query. -/
def decQuery (x : Nat) : Godel.CheckQuery :=
  (x.unpair.1, x.unpair.2.unpair.1, decList x.unpair.2.unpair.2.unpair.1,
    x.unpair.2.unpair.2.unpair.2)

section Step

def N : Code := p1
def C : Code := p2
def X : Code := p3
def G : Code := r3
def T : Code := tagOf C
def P : Code := payloadOf C
def F1 : Code := Code.left.comp P
def F2 : Code := Code.right.comp P
def R1 : Code := Code.left.comp F2
def R2 : Code := Code.right.comp F2
def S1 : Code := Code.left.comp R2
def S2 : Code := Code.right.comp R2
def U1 : Code := Code.left.comp S2
def U2 : Code := Code.right.comp S2
def GT : Code := tagOf G
def GP : Code := payloadOf G
def G1 : Code := Code.left.comp GP
def G2 : Code := Code.right.comp GP

/-- A query from its four parts. -/
def query (n c x g : Code) : Code := n.pair (c.pair (x.pair g))

/-- Encoded `some` of a stack with one, two or three entries. -/
def some1 (a : Code) : Code := Code.succ.comp (cons a .zero)
def some2 (a b : Code) : Code := Code.succ.comp (cons a (cons b .zero))
def some3 (a b c : Code) : Code := Code.succ.comp (cons a (cons b (cons c .zero)))

def is (k : Nat) (c : Code) : Code := call₂ dist c (.const k)
def inScope (n f : Code) : Code := ScopeCode.wellScoped.comp (n.pair f)

def step (ax : Code) : Code :=
  ifZero (is 1 T) (ifZero P (ifZero (hypothesis.comp (N.pair (X.pair G))) (.const 1) .zero) .zero) <|
  ifZero (is 2 T) (ifZero (ax.comp (N.pair (P.pair G))) (.const 1) .zero) <|
  ifZero (is 3 T) (ifZero (is 5 GT) (some1 (query N P (cons G1 X) G2)) .zero) <|
  ifZero (is 4 T) (ifZero (inScope N F1)
    (some2 (query N R1 X (tagged 5 (F1.pair G))) (query N R2 X F1)) .zero) <|
  ifZero (is 5 T) (some1 (query N P X (.const 1))) <|
  ifZero (is 6 T) (ifZero (is 4 GT) (some1 (query N P (cons GP X) (.const 1))) .zero) <|
  ifZero (is 7 T) (ifZero (inScope N F1) (ifZero (is 1 G)
    (some2 (query N R1 X (tagged 4 F1)) (query N R2 X F1)) .zero) .zero) <|
  ifZero (is 8 T) (some1 (query N P X (tagged 4 (tagged 4 G)))) <|
  ifZero (is 9 T) (ifZero (is 7 GT) (some2 (query N F1 X G1) (query N F2 X G2)) .zero) <|
  ifZero (is 10 T) (ifZero (inScope N F1) (some1 (query N F2 X (tagged 7 (G.pair F1)))) .zero) <|
  ifZero (is 11 T) (ifZero (inScope N F1) (some1 (query N F2 X (tagged 7 (F1.pair G)))) .zero) <|
  ifZero (is 12 T) (ifZero (is 8 GT) (some1 (query N P X G1)) .zero) <|
  ifZero (is 13 T) (ifZero (is 8 GT) (some1 (query N P X G2)) .zero) <|
  ifZero (is 14 T) (ifZero (inScope N F1) (ifZero (inScope N R1)
    (some3 (query N S1 X (tagged 8 (F1.pair R1))) (query N U1 (cons F1 X) G)
      (query N U2 (cons R1 X) G)) .zero) .zero) <|
  ifZero (is 15 T) (ifZero (is 6 GT) (some2 (query N F1 X (tagged 5 (G1.pair G2)))
    (query N F2 X (tagged 5 (G2.pair G1)))) .zero) <|
  ifZero (is 16 T) (ifZero (is 5 GT) (some1 (query N P X (tagged 6 (G1.pair G2)))) .zero) <|
  ifZero (is 17 T) (ifZero (is 5 GT) (some1 (query N P X (tagged 6 (G2.pair G1)))) .zero) <|
  ifZero (is 18 T) (ifZero (allIntro.comp (N.pair (X.pair G))) .zero
    (some1 (query (Code.succ.comp N) P (Code.left.comp (pred.comp (allIntro.comp (N.pair (X.pair G)))))
      (Code.right.comp (pred.comp (allIntro.comp (N.pair (X.pair G)))))))) <|
  ifZero (is 19 T) (ifZero (inScope (Code.succ.comp N) F1) (ifZero (call₂ sub N R1) .zero
    (ifZero (allElim.comp (N.pair (F1.pair (R1.pair G)))) .zero
      (some1 (query N R2 X (pred.comp (allElim.comp (N.pair (F1.pair (R1.pair G))))))))) .zero) <|
  ifZero (is 20 T) (ifZero (call₂ sub N F1) .zero
    (ifZero (exIntro.comp (N.pair (F1.pair G))) .zero
      (some1 (query N F2 X (pred.comp (exIntro.comp (N.pair (F1.pair G)))))))) <|
  ifZero (is 21 T) (ifZero (exElim.comp (N.pair (X.pair (F1.pair G)))) .zero
    (some2 (query N R1 X (Code.left.comp (pred.comp (exElim.comp (N.pair (X.pair (F1.pair G)))))))
      (query (Code.succ.comp N) R2
        (Code.left.comp (Code.right.comp (pred.comp (exElim.comp (N.pair (X.pair (F1.pair G)))))))
        (Code.right.comp (Code.right.comp (pred.comp (exElim.comp (N.pair (X.pair (F1.pair G)))))))))) <|
  ifZero (is 22 T) (ifZero (reflexivity.comp (N.pair (P.pair G))) (.const 1) .zero) <|
  ifZero (is 23 T) (ifZero (inScope (Code.succ.comp N) F1) (ifZero (call₂ sub N R1) .zero
    (ifZero (call₂ sub N S1) .zero
      (ifZero (eqSub.comp (N.pair (F1.pair (R1.pair (S1.pair G))))) .zero
        (some2 (query N U1 X (Code.left.comp (pred.comp
            (eqSub.comp (N.pair (F1.pair (R1.pair (S1.pair G))))))))
          (query N U2 X (Code.right.comp (pred.comp
            (eqSub.comp (N.pair (F1.pair (R1.pair (S1.pair G)))))))))))) .zero)
  .zero

end Step

/-- Push the premise items and the combine item, on `pair query (encList work)`. -/
def expand (ax : Code) : Code :=
  let s := (step ax).comp .left
  let rest := cons (Code.succ.comp (call₂ add .left .left)) .right
  ifZero s rest (listAppend.comp ((listMap (call₂ add .id .id)).comp (pred.comp s) |>.pair rest))

/-- Pop the premise results and push one exactly when the step and all premises succeed,
on `pair query (encList values)`. -/
def combine (ax : Code) : Code :=
  let s := (step ax).comp .left
  let k := ifZero s .zero (listLength.comp (pred.comp s))
  cons (ifZero s .zero (prefixOnes.comp (Code.right.pair k))) (listDrop.comp (Code.right.pair k))

/-- One on an encoded query exactly when `checkQuery` accepts it. -/
def checker (ax : Code) : Code := treeRec (expand ax) (combine ax)

/-- Zero exactly on certificate codes accepted by `checkRefutationCode`. -/
def refutationTest (ax : Code) : Code :=
  call₂ sub (.const 1) ((checker ax).comp (Code.zero.pair (Code.id.pair (Code.zero.pair (.const 1)))))

end Silmaril.Computability.BusyBeaver.ZFC.CheckerCode
